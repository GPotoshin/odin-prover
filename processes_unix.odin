#+build darwin, linux, freebsd, openbsd, netbsd
package main

import "core:c"
import "core:strings"
import "core:sync"
import "core:sys/posix"
import "core:time"
import z3 "z3"

/*
Everything that only one kind of system has is in here and in processes_windows.odin: processes, pipes, tokens, the time of the
processor and locks. See jobs.odin for what they are used for.
*/

Process :: posix.pid_t
Pipe :: posix.FD
NO_PIPE :: Pipe(-1)

make_pipe :: proc() -> (from, to: Pipe) {
	ends: [2]posix.FD
	if posix.pipe(&ends) != .OK do fail_to_start("no pipe")
	// Workers share these pipes after fork. A compiler launched by one of
	// them must not hold another worker's result pipe open until it exits.
	for fd in ends do if posix.fcntl(fd, .SETFD, i32(posix.FD_CLOEXEC)) == -1 do fail_to_start("cannot close pipe on exec")
	return ends[0], ends[1]
}

close_pipe :: proc(pipe: Pipe) { posix.close(pipe) }

// The new process is a copy of this one.
copy_process :: proc() -> Process {
	process := posix.fork()
	if process < 0 do fail_to_start("no process")
	if process == 0 do prepare_for_full_stack() // only the parent has it otherwise
	return process
}

end_of :: proc(process: Process) -> End_Of_Process {
	status: i32
	posix.waitpid(process, &status, {})
	if posix.WIFSIGNALED(status) do return .Stopped if posix.WTERMSIG(status) == .SIGKILL else .Failed
	return .Failed if posix.WIFEXITED(status) && posix.WEXITSTATUS(status) != 0 else .Fine
}

// The address space for the types, see arena.odin. It is asked for once and only the pages that are written cost anything, so a
// gigabyte of it is nothing: nothing is committed until it is used.
reserve_address_space :: proc(bytes: int) -> [^]byte {
	address := posix.mmap(nil, c.size_t(bytes), {.READ, .WRITE}, {.ANONYMOUS, .PRIVATE})
	if address == posix.MAP_FAILED do return nil
	return cast([^]byte)address
}

// Nothing has to be done for the rest of a reservation here: the pages come when they are written.
commit_address_space :: proc(data: [^]byte, bytes: int) -> bool { return true }

release_address_space :: proc(data: [^]byte, bytes: int) { if data != nil do posix.munmap(rawptr(data), c.size_t(bytes)) }

// For kill() 0 are all processes of the terminal's job, also those that aren't from here, and -1 are all of the user's.
stop_process :: proc(process: Process) { if process > 1 do posix.kill(process, .SIGKILL) }
interrupt_process :: proc(process: Process) { if process > 1 do posix.kill(process, .SIGINT) }

// A job that starts other processes leads them, so that stopping it stops all of them: a stopped job would leave behind the ones that are
// still looking for an answer, and they hold the pipe that says when the job is over.
lead_a_group :: proc() { posix.setpgid(0, 0) }
stop_group :: proc(process: Process) { if process > 1 do posix.kill(-process, .SIGKILL) }

// Without what a normal end of a program does, because that is for the original. Whoever keeps a token then takes it from everybody.
end_now :: proc "contextless" (code: i32 = 0) -> ! { give_all_tokens(); posix._exit(code) }
// Like a crash, so it gives its tokens back first
end_process :: proc(process: Process) { if process > 1 do posix.kill(process, .SIGABRT) }

// What the code of a run prints isn't for anybody.
hide_output :: proc() {
	nowhere := posix.open("/dev/null", {.WRONLY})
	if nowhere < 0 do return
	posix.dup2(nowhere, posix.STDOUT_FILENO)
	posix.dup2(nowhere, posix.STDERR_FILENO)
}

process_id :: proc() -> int { return int(posix.getpid()) }
is_orphan :: proc() -> bool { return started_by != 0 && int(posix.getppid()) != started_by }

write_all :: proc(pipe: Pipe, bytes: []byte) {
	bytes := bytes
	for len(bytes) > 0 {
		written := posix.write(pipe, raw_data(bytes), len(bytes))
		if written <= 0 do return
		bytes = bytes[written:]
	}
}

// It waits until there is something, and is false at the end.
read_more :: proc(pipe: Pipe, received: ^[dynamic]byte) -> bool {
	buffer: [1 << 14]byte
	count := posix.read(pipe, &buffer[0], len(buffer))
	if count <= 0 do return false
	append(received, ..buffer[:count])
	return true
}

// Until one of them has something, or has ended, or there is a token
wait_for :: proc(pipes: []Pipe, milliseconds: int, tokens: ^Tokens = nil) -> (is_ready: []bool) {
	waiting := make([]posix.pollfd, len(pipes) + 1, context.temp_allocator)
	for pipe, i in pipes do waiting[i] = {fd = pipe, events = {.IN}}
	waiting[len(pipes)] = {fd = tokens.pipe[0] if tokens != nil else -1, events = {.IN}}
	posix.poll(raw_data(waiting), posix.nfds_t(len(waiting)), c.int(milliseconds))
	is_ready = make([]bool, len(pipes), context.temp_allocator)
	for &ready, i in is_ready do ready = waiting[i].revents != {}
	return
}

// A pipe with one byte for each, as in make
Tokens :: struct {
	pipe: [2]posix.FD,
	held: int, // by this process
}

make_tokens :: proc(tokens: ^Tokens, count: int) {
	tokens.pipe[0], tokens.pipe[1] = make_pipe()
	posix.fcntl(tokens.pipe[0], .SETFL, posix.O_Flags{.NONBLOCK})
	tokens.held = count
	for tokens.held > 0 do give_token(tokens)
}

give_token :: proc "contextless" (tokens: ^Tokens) {
	token: byte = 1
	posix.write(tokens.pipe[1], &token, 1)
	tokens.held -= 1
}

try_token :: proc(tokens: ^Tokens) -> bool {
	token: byte
	if posix.read(tokens.pipe[0], &token, 1) != 1 do return false
	tokens.held += 1
	return true
}

// Then a crash is noticed on another one.
@(private = "file")
prepare_for_full_stack :: proc() {
	@(static) stack: [posix.SIGSTKSZ]byte
	other := posix.stack_t{ss_sp = &stack, ss_size = len(stack)}
	posix.sigaltstack(&other, nil)
}

@(private = "file")
first_process: posix.pid_t

listen_to_crashes :: proc() {
	first_process = posix.getpid()
	prepare_for_full_stack()
	action := posix.sigaction_t{sa_flags = {.ONSTACK, .RESETHAND}}
	action.sa_handler = proc "c" (signal: posix.Signal) {
		// Returning to a faulting instruction can repeatedly raise SIGTRAP.
		// The parent treats a nonzero worker exit as a failed attempt. Nobody else would say that the parent has crashed.
		@(static, rodata) text := "1prover has crashed. That is a mistake in 1prover, and nothing of this run is a result\n"
		if posix.getpid() == first_process do posix.write(posix.STDERR_FILENO, raw_data(text), len(text))
		end_now(1)
	}
	for signal in ([]posix.Signal{.SIGSEGV, .SIGBUS, .SIGILL, .SIGABRT, .SIGFPE, .SIGTRAP, .SIGXCPU}) do posix.sigaction(signal, &action, nil)
}

listen_to_interrupts :: proc() {
	for signal in ([]posix.Signal{.SIGINT, .SIGTERM, .SIGHUP}) {
		before := posix.signal(signal, proc "c" (_: posix.Signal) { note_interrupt() })
		if before == auto_cast posix.SIG_IGN do posix.signal(signal, before) // nohup
	}
}

// Until another program has unlocked it. The system also does that when it ends.
Lock :: posix.FD

lock_file :: proc(path: string) -> Lock {
	file := posix.open(strings.clone_to_cstring(path, context.temp_allocator), {.RDWR, .CREAT}, {.IRUSR, .IWUSR})
	if file < 0 do return file
	all := posix.flock{l_type = .WRLCK}
	posix.fcntl(file, .SETLKW, &all)
	return file
}

unlock_file :: proc(lock: Lock) { if lock >= 0 do posix.close(lock) }

// Only the time of the processor counts, so that everything that is proved is also proved while the computer is busy.
time_of_processor :: proc() -> time.Duration {
	now: posix.timespec
	posix.clock_gettime(.PROCESS_CPUTIME_ID, &now)
	return time.Duration(now.tv_sec) * time.Second + time.Duration(now.tv_nsec)
}

limit_seconds :: proc(seconds: int) {
	limit := posix.rlimit{rlim_cur = posix.rlim_t(time_of_processor() / time.Second) + posix.rlim_t(seconds), rlim_max = MOST_SECONDS}
	posix.setrlimit(.CPU, &limit)
}

@(private = "file")
set_timer :: proc "contextless" (timer: posix.ITimer, milliseconds: u32, again: u32 = 0) {
	as_timeval :: proc "contextless" (ms: u32) -> posix.timeval { return {tv_sec = posix.time_t(ms / 1000), tv_usec = posix.suseconds_t(ms % 1000 * 1000)} }
	limits := posix.itimerval{it_value = as_timeval(milliseconds), it_interval = as_timeval(again)}
	posix.setitimer(timer, &limits, nil)
}

HAS_TIMERS :: true

// For one question: Z3 is asked to stop, and if it doesn't then the whole attempt ends.
start_timer :: proc(milliseconds, patience: u32) {
	is_out_of_time = false
	posix.signal(.SIGVTALRM, proc "c" (_: posix.Signal) {
		if is_out_of_time do end_now() // Z3 doesn't always look at it
		is_out_of_time = true
		// Not z3.interrupt(): if the answer was there just before, that would stop whatever comes next.
		sync.atomic_store(&is_interrupting, true)
		if solver := sync.atomic_load(&running_solver); solver != nil do z3.solver_interrupt(z3_context, solver)
		sync.atomic_store(&is_interrupting, false)
	})
	set_timer(.VIRTUAL, milliseconds, patience)
}

stop_timer :: proc() { set_timer(.VIRTUAL, 0) }

// For a whole attempt: after that time it says that it pauses, and goes on where it is when it gets more, see attempts.odin. All of that happens
// inside of the signal, so whatever Z3 is doing doesn't notice it.
@(private = "file")
pausing: struct {
	control, pipe: Pipe,
	parent: posix.pid_t,
	thread: posix.pthread_t,
}

begin_to_pause :: proc(control, pipe: Pipe, milliseconds: u32) {
	pausing = {control, pipe, posix.getppid(), posix.pthread_self()}
	posix.signal(.SIGPROF, proc "c" (signal: posix.Signal) {
		if !posix.pthread_equal(posix.pthread_self(), pausing.thread) { // the others would only stop themselves
			posix.pthread_kill(pausing.thread, signal)
			return
		}
		error := posix.errno()
		defer posix.errno(error)
		note: byte = PAUSED
		posix.write(pausing.pipe, &note, 1)
		waiting := posix.pollfd{fd = pausing.control, events = {.IN}}
		for posix.poll(&waiting, 1, 1000) <= 0 do if posix.getppid() != pausing.parent do end_now()
		more: [4]byte
		if posix.read(pausing.control, &more[0], len(more)) != len(more) do end_now()
		set_timer(.PROF, transmute(u32)more)
	})
	set_timer(.PROF, milliseconds)
}

never_pause_again :: proc() { set_timer(.PROF, 0) }
