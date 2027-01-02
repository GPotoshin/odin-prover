/* The library in the Sublime package. It parses a text with tree-sitter, and says for every part of it which color name it has.

Sublime counts characters. Therefore the text comes as UTF-32, and a place in a tree divided by four is a place in Sublime. */
package highlight

import "base:runtime"
import "core:slice"
import "core:text/regex"
import "core:unicode/utf8"

foreign import languages "../build/languages.a"

Language :: distinct rawptr
Parser   :: distinct rawptr
Tree     :: distinct rawptr
Query    :: distinct rawptr
Cursor   :: distinct rawptr
Point    :: struct { row, column: u32 }
Edit     :: struct { start, old_end, new_end: u32, start_point, old_end_point, new_end_point: Point }
Node     :: struct { state: [4]u32, id: rawptr, tree: Tree }
Capture  :: struct { node: Node, name: u32 }
Match    :: struct { id: u32, pattern, count: u16, captures: [^]Capture }
Step     :: struct { kind: enum i32 { Done, Capture, String }, value: u32 }
Input    :: struct {
	text:     rawptr,
	read:     proc "c" (text: rawptr, at: u32, _: Point, count: ^u32) -> rawptr,
	encoding: enum i32 { Custom = 3 },
	decode:   proc "c" (text: [^]u8, count: u32, char: ^i32) -> u32,
}

@(default_calling_convention = "c")
foreign languages {
	tree_sitter_odin      :: proc() -> Language ---
	tree_sitter_oneprover :: proc() -> Language ---

	ts_parser_new          :: proc() -> Parser ---
	ts_parser_set_language :: proc(parser: Parser, language: Language) -> bool ---
	ts_parser_parse        :: proc(parser: Parser, old: Tree, input: Input) -> Tree ---
	ts_tree_root_node      :: proc(tree: Tree) -> Node ---
	ts_tree_edit           :: proc(tree: Tree, edit: ^Edit) ---
	ts_tree_delete         :: proc(tree: Tree) ---
	ts_node_start_byte     :: proc(node: Node) -> u32 ---
	ts_node_end_byte       :: proc(node: Node) -> u32 ---
	ts_node_parent         :: proc(node: Node) -> Node ---
	ts_node_type           :: proc(node: Node) -> cstring ---

	ts_query_new                    :: proc(language: Language, text: [^]u8, count: u32, error_at: ^u32, error: ^i32) -> Query ---
	ts_query_pattern_count          :: proc(query: Query) -> u32 ---
	ts_query_capture_count          :: proc(query: Query) -> u32 ---
	ts_query_capture_name_for_id    :: proc(query: Query, id: u32, count: ^u32) -> [^]u8 ---
	ts_query_string_value_for_id    :: proc(query: Query, id: u32, count: ^u32) -> [^]u8 ---
	ts_query_predicates_for_pattern :: proc(query: Query, pattern: u32, count: ^u32) -> [^]Step ---
	ts_query_cursor_new             :: proc() -> Cursor ---
	ts_query_cursor_exec            :: proc(cursor: Cursor, query: Query, node: Node) ---
	ts_query_cursor_next_capture    :: proc(cursor: Cursor, match: ^Match, index: ^u32) -> bool ---
	ts_query_cursor_remove_match    :: proc(cursor: Cursor, id: u32) ---
}

INJECTION :: "injection.content"
NOT_SHOWN :: []string{"spell", "error", INJECTION}

// A language and its colors. 'clauses' is the one for what is captured as INJECTION.
Highlighter :: struct {
	parser:   Parser,
	query:    Query,
	cursor:   Cursor,
	names:    []string,
	patterns: [][]Predicate,
	clauses:  ^Highlighter,
}

Predicate :: struct {
	capture: u32,
	words:   []string, // the text is one of them
	regex:   Maybe(regex.Regular_Expression),
	parents: []string, // the node isn't directly in one of them
}

Document :: struct {
	highlighter: ^Highlighter,
	text:        []rune,
	tree:        Tree,
	colors:      []u16, // for every character: 0, or the number of the color name plus one. After the names of Odin come those of the clauses.
	spans:       [dynamic]Span,
}

Span :: struct { color, start, end: u32 }

@(export) highlighter_new :: proc "c" (is_odin: bool, query: [^]u8, count: u32, clauses: ^Highlighter, error_at: ^u32) -> ^Highlighter {
	context = runtime.default_context()
	language := tree_sitter_odin() if is_odin else tree_sitter_oneprover()
	error: i32
	h := new_clone(Highlighter{parser = ts_parser_new(), query = ts_query_new(language, query, count, error_at, &error), cursor = ts_query_cursor_new(), clauses = clauses})
	if h.query == nil || !ts_parser_set_language(h.parser, language) do return nil

	h.names = make([]string, ts_query_capture_count(h.query))
	for &name, i in h.names do name = text_of(h.query, u32(i), ts_query_capture_name_for_id)
	h.patterns = make([][]Predicate, ts_query_pattern_count(h.query))
	for &pattern, i in h.patterns {
		length: u32
		steps := ts_query_predicates_for_pattern(h.query, u32(i), &length)[:length]
		predicates: [dynamic]Predicate
		for len(steps) > 0 {
			end, _ := slice.linear_search_proc(steps, proc(step: Step) -> bool { return step.kind == .Done })
			if predicate, ok := new_predicate(h.query, steps[:end]); ok do append(&predicates, predicate)
			steps = steps[end + 1:]
		}
		pattern = predicates[:]
	}
	return h
}

// The name of a color, or nothing if there are no more
@(export) highlighter_name :: proc "c" (h: ^Highlighter, color: u32, count: ^u32) -> [^]u8 {
	if int(color) < len(h.names) {
		count^ = u32(len(h.names[color]))
		return raw_data(h.names[color])
	}
	return highlighter_name(h.clauses, color - u32(len(h.names)), count) if h.clauses != nil else nil
}

@(export) document_new :: proc "c" (h: ^Highlighter) -> ^Document {
	context = runtime.default_context()
	return new_clone(Document{highlighter = h})
}

@(export) document_delete :: proc "c" (d: ^Document) {
	context = runtime.default_context()
	if d.tree != nil do ts_tree_delete(d.tree)
	delete(d.text)
	delete(d.colors)
	delete(d.spans)
	free(d)
}

// What changed is found by comparing with the last text, so that nobody has to keep a record of it
@(export) document_update :: proc "c" (d: ^Document, chars: [^]rune, count: int, spans: ^[^]Span) -> int {
	context = runtime.default_context()
	defer free_all(context.temp_allocator)
	text := slice.clone(chars[:count])
	if d.tree != nil {
		same := min(len(text), len(d.text))
		start := 0
		for start < same && text[start] == d.text[start] do start += 1
		end := 0
		for end < same - start && text[len(text) - 1 - end] == d.text[len(d.text) - 1 - end] do end += 1
		old_end, new_end := len(d.text) - end, len(text) - end
		ts_tree_edit(d.tree, &Edit{4 * u32(start), 4 * u32(old_end), 4 * u32(new_end), point(text, start), point(d.text, old_end), point(text, new_end)})
	}
	tree := parse(d.highlighter, d.tree, text)
	if d.tree != nil do ts_tree_delete(d.tree)
	delete(d.text)
	delete(d.colors)
	d.tree, d.text, d.colors = tree, text, make([]u16, len(text))
	paint(d.highlighter, tree, text, d.colors, 1)

	clear(&d.spans)
	for start := 0; start < len(text); {
		end := start + 1
		for end < len(text) && d.colors[end] == d.colors[start] do end += 1
		if d.colors[start] != 0 do append(&d.spans, Span{u32(d.colors[start]) - 1, u32(start), u32(end)})
		start = end
	}
	slice.stable_sort_by(d.spans[:], proc(a, b: Span) -> bool { return a.color < b.color })
	spans^ = raw_data(d.spans)
	return len(d.spans)
}

parse :: proc(h: ^Highlighter, old: Tree, text: []rune) -> Tree {
	text := text
	read :: proc "c" (text: rawptr, at: u32, _: Point, count: ^u32) -> rawptr {
		rest := (cast(^[]rune)text)^[min(int(at / 4), len((cast(^[]rune)text)^)):]
		count^ = u32(4 * len(rest))
		return raw_data(rest)
	}
	decode :: proc "c" (text: [^]u8, count: u32, char: ^i32) -> u32 {
		char^ = (cast(^i32)text)^
		return 4
	}
	return ts_parser_parse(h.parser, old, {&text, read, .Custom, decode})
}

// What comes later counts: the inner node after the outer one, and for the same node the later pattern
paint :: proc(h: ^Highlighter, tree: Tree, text: []rune, colors: []u16, first: int) {
	ts_query_cursor_exec(h.cursor, h.query, ts_tree_root_node(tree))
	match: Match
	index: u32
	next: for ts_query_cursor_next_capture(h.cursor, &match, &index) {
		for predicate in h.patterns[match.pattern] do for capture in match.captures[:match.count] do if capture.name == predicate.capture && !holds(predicate, capture.node, text) {
			ts_query_cursor_remove_match(h.cursor, match.id)
			continue next
		}
		capture := match.captures[index]
		start, end := range_of(capture.node)
		if h.names[capture.name] == INJECTION && h.clauses != nil {
			inner := parse(h.clauses, nil, text[start:end])
			paint(h.clauses, inner, text[start:end], colors[start:end], first + len(h.names))
			ts_tree_delete(inner)
		}
		if !slice.contains(NOT_SHOWN, h.names[capture.name]) do slice.fill(colors[start:end], u16(first) + u16(capture.name))
	}
}

new_predicate :: proc(query: Query, steps: []Step) -> (predicate: Predicate, ok: bool) {
	if len(steps) < 3 || steps[1].kind != .Capture do return
	words := make([]string, len(steps) - 2)
	for &word, i in words do word = text_of(query, steps[i + 2].value, ts_query_string_value_for_id)
	predicate.capture = steps[1].value
	switch text_of(query, steps[0].value, ts_query_string_value_for_id) {
	case "eq?", "any-of?":         predicate.words = words
	case "not-has-parent?":        predicate.parents = words
	case "match?", "lua-match?":   predicate.regex = regex.create(words[0]) or_else panic("This pattern isn't understood")
	case:                          return
	}
	return predicate, true
}

holds :: proc(predicate: Predicate, node: Node, text: []rune) -> bool {
	if predicate.parents != nil {
		parent := ts_node_parent(node)
		return parent.id == nil || !slice.contains(predicate.parents, string(ts_node_type(parent)))
	}
	start, end := range_of(node)
	word := utf8.runes_to_string(text[start:end], context.temp_allocator)
	if predicate.words != nil do return slice.contains(predicate.words, word)
	_, found := regex.match(predicate.regex.?, word, context.temp_allocator)
	return found
}

range_of :: proc(node: Node) -> (start, end: int) { return int(ts_node_start_byte(node) / 4), int(ts_node_end_byte(node) / 4) }

point :: proc(text: []rune, at: int) -> (p: Point) {
	start := at
	for start > 0 && text[start - 1] != '\n' do start -= 1
	return {u32(slice.count(text[:start], '\n')), 4 * u32(at - start)}
}

text_of :: proc(query: Query, id: u32, get: proc "c" (_: Query, _: u32, _: ^u32) -> [^]u8) -> string {
	count: u32
	text := get(query, id, &count)
	return string(text[:count])
}
