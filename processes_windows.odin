#+build windows
package main

import "core:strings"
import "core:sys/windows"
import "core:time"

/*
The same as in processes_unix.odin. Every attempt begins with everything that is known about the theorem, so a new process has to be a
copy of this one. Windows can do that, but only ntdll has it, and what is copied has no console: it only calculates, writes into its
pipe and ends.
*/

foreign import ntdll "system:ntdll.lib"

@(private = "file")
Copied_Process :: struct {
	length: u32,
	process, thread: windows.HANDLE,
	id, thread_id: windows.HANDLE,
	image: [64]byte,
}

@(default_calling_convention = "system", private = "file")
foreign ntdll {
	RtlCloneUserProcess :: proc(flags: u32, process_security, thread_security: rawptr, debug_port: windows.HANDLE, copied: ^Copied_Process) -> i32 ---
	NtTerminateProcess :: proc(process: windows.HANDLE, status: i32) -> i32 ---
}

foreign import kernel32 "system:Kernel32.lib"

@(default_calling_convention = "system", private = "file")
foreign kernel32 {
	CreateJobObjectW :: proc(security: rawptr, name: rawptr) -> windows.HANDLE ---
	SetInformationJobObject :: proc(job: windows.HANDLE, class: i32, information: rawptr, length: u32) -> windows.BOOL ---
	AssignProcessToJobObject :: proc(job, process: windows.HANDLE) -> windows.BOOL ---
}

// JOBOBJECT_EXTENDED_LIMIT_INFORMATION
@(private = "file")
Job_Limits :: struct {
	process_time, job_time: i64,
	flags: u32,
	least_memory, most_memory: uint,
	active: u32,
	affinity: uint,
	priority, scheduling: u32,
	counters: [6]u64,
	memory: [4]uint,
}

Process :: distinct uintptr // 0 in the copy
Pipe :: distinct uintptr
NO_PIPE :: max(Pipe)

@(private = "file")
as_handle :: proc "contextless" (handle: $T) -> windows.HANDLE { return windows.HANDLE(uintptr(handle)) }

@(private = "file")
for_copies := windows.SECURITY_ATTRIBUTES{nLength = size_of(windows.SECURITY_ATTRIBUTES), bInheritHandle = true}

make_pipe :: proc() -> (from, to: Pipe) {
	ends: [2]windows.HANDLE
	if !windows.CreatePipe(&ends[0], &ends[1], &for_copies, 1 << 16) do fail_to_start("no pipe")
	return Pipe(uintptr(ends[0])), Pipe(uintptr(ends[1]))
}

close_pipe :: proc(pipe: Pipe) { windows.CloseHandle(as_handle(pipe)) }

// If this program ends then all copies do.
@(private = "file")
job: windows.HANDLE

copy_process :: proc() -> Process {
	if job == nil {
		EXTENDED_LIMITS :: 9
		KILL_ON_JOB_CLOSE :: 0x2000
		job = CreateJobObjectW(nil, nil)
		limits := Job_Limits{flags = KILL_ON_JOB_CLOSE}
		SetInformationJobObject(job, EXTENDED_LIMITS, &limits, size_of(limits))
		AssignProcessToJobObject(job, windows.GetCurrentProcess())
	}
	INHERIT_HANDLES :: 2
	IS_COPY :: 297
	copied := Copied_Process{length = size_of(Copied_Process)}
	switch RtlCloneUserProcess(INHERIT_HANDLES, nil, nil, nil, &copied) {
	case IS_COPY: return 0
	case 0:
		windows.CloseHandle(copied.thread)
		return Process(uintptr(copied.process))
	}
	fail_to_start("no process")
}

@(private = "file")
WAS_STOPPED :: 137

end_of :: proc(process: Process) -> End_Of_Process {
	windows.WaitForSingleObject(as_handle(process), windows.INFINITE)
	code: u32
	windows.GetExitCodeProcess(as_handle(process), &code)
	windows.CloseHandle(as_handle(process))
	return .Fine if code == 0 else .Stopped if code == WAS_STOPPED else .Failed
}

// See processes_unix.odin. Here a reserved range has to be committed before it can be written, which is done in pieces as the
// arena grows, so that not a gigabyte of it is committed at once.
reserve_address_space :: proc(bytes: int) -> [^]byte {
	address := windows.VirtualAlloc(nil, uint(bytes), windows.MEM_RESERVE, windows.PAGE_READWRITE)
	return cast([^]byte)address
}

commit_address_space :: proc(data: [^]byte, bytes: int) -> bool {
	return windows.VirtualAlloc(rawptr(data), uint(bytes), windows.MEM_COMMIT, windows.PAGE_READWRITE) != nil
}

release_address_space :: proc(data: [^]byte, bytes: int) { if data != nil do windows.VirtualFree(rawptr(data), 0, windows.MEM_RELEASE) }

stop_process :: proc(process: Process) { if process != 0 do windows.TerminateProcess(as_handle(process), WAS_STOPPED) }
end_process :: proc(process: Process) { stop_process(process) } // nobody can ask it to end by itself
lead_a_group :: proc() {} // see 'job'
stop_group :: proc(process: Process) { stop_process(process) }
interrupt_process :: proc(process: Process) {} // every process with a console gets it by itself, and the others are stopped soon

end_now :: proc "contextless" (code: i32 = 0) -> ! {
	give_all_tokens()
	NtTerminateProcess(windows.GetCurrentProcess(), code)
	for {}
}

hide_output :: proc() {} // a copied process has no console

process_id :: proc() -> int { return int(windows.GetCurrentProcessId()) }
is_orphan :: proc() -> bool { return false } // see 'job'

write_all :: proc(pipe: Pipe, bytes: []byte) {
	bytes := bytes
	for len(bytes) > 0 {
		written: u32
		if !windows.WriteFile(as_handle(pipe), raw_data(bytes), u32(min(len(bytes), 1 << 15)), &written, nil) || written == 0 do return
		bytes = bytes[written:]
	}
}

read_more :: proc(pipe: Pipe, received: ^[dynamic]byte) -> bool {
	buffer: [1 << 14]byte
	count: u32
	if !windows.ReadFile(as_handle(pipe), &buffer[0], len(buffer), &count, nil) || count == 0 do return false
	append(received, ..buffer[:count])
	return true
}

// Nothing waits for a few pipes at once here.
wait_for :: proc(pipes: []Pipe, milliseconds: int, tokens: ^Tokens = nil) -> (is_ready: []bool) {
	is_ready = make([]bool, len(pipes), context.temp_allocator)
	start := time.tick_now()
	for {
		is_any := false
		for pipe, i in pipes do if pipe != NO_PIPE {
			available: u32
			is_open := windows.PeekNamedPipe(as_handle(pipe), nil, 0, nil, &available, nil)
			is_ready[i] = !bool(is_open) || available > 0
			is_any ||= is_ready[i]
		}
		if tokens != nil && try_token(tokens) {
			give_token(tokens)
			is_any = true
		}
		if is_any || time.tick_since(start) >= time.Duration(milliseconds) * time.Millisecond do return
		windows.Sleep(1)
	}
}

Tokens :: struct {
	semaphore: windows.HANDLE,
	held: int, // by this process
}

make_tokens :: proc(tokens: ^Tokens, count: int) {
	tokens.semaphore = windows.CreateSemaphoreW(&for_copies, i32(count), 1 << 20, nil)
	if tokens.semaphore == nil do fail_to_start("no semaphore")
}

give_token :: proc "contextless" (tokens: ^Tokens) {
	windows.ReleaseSemaphore(tokens.semaphore, 1, nil)
	tokens.held -= 1
}

try_token :: proc(tokens: ^Tokens) -> bool {
	if windows.WaitForSingleObject(tokens.semaphore, 0) != windows.WAIT_OBJECT_0 do return false
	tokens.held += 1
	return true
}

listen_to_crashes :: proc() {
	windows.SetUnhandledExceptionFilter(proc "system" (_: ^windows.EXCEPTION_POINTERS) -> windows.LONG {
		give_all_tokens()
		return windows.EXCEPTION_EXECUTE_HANDLER
	})
}

listen_to_interrupts :: proc() {
	windows.SetConsoleCtrlHandler(proc "system" (_: u32) -> windows.BOOL { note_interrupt(); return true }, true)
}

Lock :: windows.HANDLE

lock_file :: proc(path: string) -> Lock {
	file := windows.CreateFileW(windows.utf8_to_wstring(path), windows.GENERIC_READ | windows.GENERIC_WRITE, windows.FILE_SHARE_READ | windows.FILE_SHARE_WRITE, nil, windows.OPEN_ALWAYS, windows.FILE_ATTRIBUTE_NORMAL, nil)
	if file == windows.INVALID_HANDLE_VALUE do return file
	nowhere: windows.OVERLAPPED
	windows.LockFileEx(file, windows.LOCKFILE_EXCLUSIVE_LOCK, 0, 1, 0, &nowhere)
	return file
}

unlock_file :: proc(lock: Lock) { if lock != windows.INVALID_HANDLE_VALUE do windows.CloseHandle(lock) }

time_of_processor :: proc() -> time.Duration {
	created, ended, kernel, user: windows.FILETIME
	windows.GetProcessTimes(windows.GetCurrentProcess(), &created, &ended, &kernel, &user)
	ticks :: proc(t: windows.FILETIME) -> i64 { return i64(t.dwHighDateTime) << 32 | i64(t.dwLowDateTime) }
	return time.Duration(100 * (ticks(kernel) + ticks(user)))
}

// A copy has only one thread and gets no signals, so the process that waits for it has to look at the clock.
HAS_TIMERS :: false
limit_seconds :: proc(seconds: int) {}
begin_to_pause :: proc(control, pipe: Pipe, milliseconds: u32) {} // it is stopped, and begins again when it has another turn
never_pause_again :: proc() {}
start_timer :: proc(milliseconds, patience: u32) { is_out_of_time = false }
stop_timer :: proc() {}
