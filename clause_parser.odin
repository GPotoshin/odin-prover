package main

import "core:fmt"
import "core:odin/ast"
import "core:slice"
import "core:strings"
import "core:text/scanner"
import "core:unicode"

Clause_Parser :: struct {
	s: scanner.Scanner,
	imports: []Import,
	first_line: int, // where the text of the scanner starts in the file
	lines, lines_until: int,
	tok: rune,
	text: string,
	pos, last_end: int,
	op: Node_Id,
	in_header: bool, // of a switch, or behind 'decreases': there a '{' isn't the start of a struct
	is_real: bool, // inside of a #Real, or of an @Verif @Real
	whole_from: int, // where the clause starts, without its keyword
	in_proof: bool,
}

RANGE :: rune(-100)

REAL_MARK :: "#Real"

IN_RANGE :: "in"

advance_token :: proc(parser: ^Clause_Parser) {
	parser.last_end = scanner.position(&parser.s).offset
	parser.tok = scanner.scan(&parser.s)
	if parser.s.error_count > 0 do parser.tok = scanner.EOF
	parser.text = scanner.token_text(&parser.s) if parser.tok != scanner.EOF else ""
	parser.pos = parser.s.tok_pos
	parser.op = .None
	if parser.tok > 0 {
		for end := parser.pos + 2; end <= len(parser.s.src) && slice.contains(LONG_SYMBOLS[:], parser.s.src[parser.pos:end]); end += 1 {
			scanner.next(&parser.s)
			parser.text = parser.s.src[parser.pos:end]
		}
		if strings.has_prefix(parser.text, "..") do parser.tok = RANGE
		if parser.tok == '#' && unicode.is_letter(scanner.peek(&parser.s)) && scanner.scan(&parser.s) == scanner.Ident do parser.text = parser.s.src[parser.pos:parser.s.tok_end]
	}
	if parser.tok == scanner.Int do if end := end_of_float(parser.s.src, parser.pos + len(parser.text)); end >= 0 {
		for scanner.position(&parser.s).offset < end do scanner.next(&parser.s)
		parser.tok, parser.text = scanner.Float, parser.s.src[parser.pos:end]
	}
	if parser.tok == scanner.Int || parser.tok == scanner.Float do if end := parser.pos + len(parser.text) + 1; end <= len(parser.s.src) && parser.s.src[end-1] == 'i' && (end == len(parser.s.src) || !is_part_of_name(parser.s.src[end])) { // 2i
		scanner.next(&parser.s)
		parser.tok, parser.text = scanner.Float, parser.s.src[parser.pos:end]
	}
	if parser.tok == scanner.Ident && scanner.peek(&parser.s) == '.' do for other in parser.imports do if other.name == parser.text {
		ahead := parser.s
		scanner.next(&ahead)
		if scanner.scan(&ahead) != scanner.Ident do break
		// What 1prover knows of a package of Odin, as intrinsics.count_ones, is built in without the name of the package.
		parser.text = parser.s.src[parser.pos if other.owner != nil else ahead.tok_pos:ahead.tok_end]
		parser.s = ahead
		break
	}
	for operator, id in operators do if operator.text == parser.text && operator.precedence < SINGLE do parser.op = id
}

end_of_digits :: proc(src: string, start: int) -> int {
	at := start
	for at < len(src) && (src[at] >= '0' && src[at] <= '9' || src[at] == '_') do at += 1
	return at
}

// Where the rest of a number like 0.5 or 1e-3 ends, or -1. In 0..<n and in x.0.next there is none.
end_of_float :: proc(src: string, at: int) -> int {
	end := at
	if at < len(src) && src[at] == '.' do if after := end_of_digits(src, at + 1); after > at + 1 do end = after
	if end < len(src) && (src[end] == 'e' || src[end] == 'E') {
		from := end + 1
		if from < len(src) && (src[from] == '-' || src[from] == '+') do from += 1
		if after := end_of_digits(src, from); after > from do end = after
	}
	return end if end > at else -1
}

@(rodata)
LONG_SYMBOLS := [?]string{"%%", "&&", "&~", "||", "==", "==>", "!=", ">=", ">>", "<=", "<<", "::", ":=", "->", "..", "..<", "..=", "<==", "<==>", "=>", "<>", "/\\", "\\/"}

// Written in other provers, and what it is here
@(rodata)
FOREIGN := [?][2]string{{"<==>", "=="}, {"=>", "==>"}, {"<>", "!="}, {"/\\", "&&"}, {"\\/", "||"}}

new_node :: proc(parser: ^Clause_Parser, type: Node_Type) -> (node: ^Ast_Node) {
	node = new(Ast_Node)
	node.type = type
	node.id = parser.op if type == .Rel || type == .Func else .None
	node.text = parser.text
	node.pos = parser.pos
	node.line = current_line(parser)
	if parser.is_real do node.traversal_flags += {.Real}
	return
}

next_text :: proc(parser: Clause_Parser) -> string {
	ahead := parser
	advance_token(&ahead)
	return ahead.text
}

current_line :: proc(parser: ^Clause_Parser) -> int {
	position := parser.pos if parser.tok != scanner.EOF else len(parser.s.src)
	parser.lines += strings.count(parser.s.src[parser.lines_until:max(position, parser.lines_until)], "\n")
	parser.lines_until = max(position, parser.lines_until)
	return parser.first_line + parser.lines
}

@(rodata) CLAUSE_WORDS := [?]string{"requires", "ensures", "invariant", "decreases", "assert", "use", "label", "ghost", "witness", "modifies", "where", "trusted"}

syntax_error :: proc(parser: ^Clause_Parser, expected: string) -> (ok: bool) {
	if verifier != nil && verifier.is_quiet do return false
	line := current_line(parser)
	for symbol in FOREIGN do if parser.text == symbol[0] {
		tell(.Not_Verified, line, "", "expected %s, got '%s', which is written '%s' here", expected, symbol[0], symbol[1])
		return false
	}
	if parser.tok == scanner.EOF do tell(.Not_Verified, line, "", "expected %s, got %s", expected, "end of clause" if parser.s.error_count == 0 else "a string, rune or number that isn't complete")
	else do tell(.Not_Verified, line, "", "expected %s, got '%s'%s", expected, parser.text, did_you_mean(parser.text, CLAUSE_WORDS[:]) if strings.has_prefix(expected, "requires") else ", and #Real is the only word with a '#'" if parser.tok == '#' else "")
	return false
}

// Operators of the same precedence are left associative, except for a ==> (b ==> c). x if cond else y binds the loosest, at 0.
parse_expression :: proc(parser: ^Clause_Parser, min_prec: int = 0) -> (left: ^Ast_Node, ok: bool) {
	left = parse_operand(parser) or_return
	for parser.op != .None && precedence(parser.op) >= min_prec {
		if is_out := parser.op == .Not_In; (parser.op == .In || is_out) && is_range_ahead(parser^) {
			advance_token(parser)
			low := parse_expression(parser, precedence(.Plus)) or_return
			op: Node_Id = .Leq if parser.text == "..=" else .Less
			advance_token(parser)
			high := parse_expression(parser, precedence(.Plus)) or_return
			left = join_nodes(.And, join_nodes(.Leq, low, left), join_nodes(op, left, high))
			left.traversal_flags += {.Range}
			if is_out do left = opposite_of(left)
			continue
		}
		node := new_node(parser, .Func if precedence(parser.op) >= precedence(.Plus) else .Rel)
		advance_token(parser)
		right := parse_expression(parser, precedence(node.id) + (0 if node.id == .Implies else 1)) or_return
		append(&node.children, left, right)
		left = node
	}
	is_next_line := parser.pos > parser.last_end && strings.contains(parser.s.src[parser.last_end:parser.pos], "\n")
	if is_next_line && !parser.in_proof && parser.text == "if" {
		line := parser.s.src[parser.pos:]
		if end := strings.index_byte(line, '\n'); end >= 0 do line = line[:end]
		if strings.has_suffix(strings.trim_space(line), "{") {
			tell(.Not_Verified, current_line(parser), "", "the steps of a proof have a block of their own: proof {{ %s ... }} }}", strings.trim_space(line))
			return
		}
	}
	is_next_line &&= parser.in_proof // there it is a statement
	if min_prec == 0 && parser.tok == scanner.Ident && parser.text == "if" && !is_next_line {
		node := new_node(parser, .If)
		advance_token(parser)
		condition := parse_expression(parser, 1) or_return
		expect_token(parser, "else") or_return
		append(&node.children, condition, left, parse_expression(parser) or_return)
		left = node
	}
	if min_prec == 0 && parser.text == "?" { // cond ? x : y
		node := new_node(parser, .If)
		advance_token(parser)
		append(&node.children, left, parse_expression(parser) or_return)
		expect_token(parser, ":") or_return
		append(&node.children, parse_expression(parser) or_return)
		left = node
	}
	return left, true
}

is_range_ahead :: proc(parser: Clause_Parser) -> bool {
	parser := parser
	depth := 0
	for {
		advance_token(&parser)
		switch parser.tok {
		case scanner.EOF, '{', '}', ',': return false
		case '(', '[': depth += 1
		case ')', ']':
			depth -= 1
			if depth < 0 do return false
		case RANGE: if depth == 0 do return parser.text != ".."
		}
		if depth == 0 && parser.op != .None && precedence(parser.op) < precedence(.Plus) do return false
	}
}

parse_whole_clause :: proc(parser: ^Clause_Parser) -> (node: ^Ast_Node, ok: bool) {
	parser.whole_from = parser.pos
	return parse_expression(parser)
}

// '#Real(x < y) && z' is only about what is in the brackets, with a space before them or without. Without brackets it is about the whole clause, so
// then it can only be the first thing in it.
parse_real :: proc(parser: ^Clause_Parser) -> (node: ^Ast_Node, ok: bool) {
	was_real := parser.is_real
	parser.is_real = true
	defer parser.is_real = was_real
	is_first := parser.pos == parser.whole_from
	advance_token(parser)
	is_part := parser.tok == '('
	if !is_part && !is_first do return nil, syntax_error(parser, fmt.tprintf("brackets that say what is exact, like %s(x < y)", REAL_MARK))
	if is_part do advance_token(parser)
	node = parse_expression(parser) or_return
	node.traversal_flags += {.As_Real}
	return node, !is_part || expect_token(parser, ")")
}

parse_operand :: proc(parser: ^Clause_Parser) -> (node: ^Ast_Node, ok: bool) {
	if parser.text == REAL_MARK do return parse_real(parser)
	if prefix := parser.text; slice.contains([]string{"-", "!", "~", "&", "transmute"}, prefix) {
		node = new_node(parser, .Address if prefix == "&" else .Convert if prefix == "transmute" else .Func)
		node.id = .Neg if prefix == "-" else .Not if prefix == "!" else .Bit_Not if prefix == "~" else .None
		advance_token(parser)
		if node.type == .Convert {
			expect_token(parser, "(") or_return
			node.type_name = parse_type_name(parser) or_return
			expect_token(parser, ")") or_return
		}
		append(&node.children, parse_operand(parser) or_return)
		return node, true
	}
	node = parse_primary(parser) or_return
	for {
		parent: ^Ast_Node
		switch parser.tok {
		case '{':
			if parser.in_header do return node, true
			parent = new_node(parser, .Struct)
			advance_token(parser)
			append(&parent.children, node)
			for parser.tok != '}' {
				set := new_node(parser, .Set)
				if parser.tok == scanner.Ident && next_text(parser^) == "=" {
					advance_token(parser)
					advance_token(parser)
				} else do set.text = ""
				append(&set.children, parse_expression(parser) or_return)
				append(&parent.children, set)
				accept_token(parser, ",") or_break
			}
			expect_token(parser, "}") or_return
		case '[':
			parent = new_node(parser, .Index)
			advance_token(parser)
			append(&parent.children, node)
			append(&parent.children, parse_expression(parser) or_return if parser.text != ":" else new_node(parser, .None))
			if parser.text == ":" {
				parent.type = .Part
				advance_token(parser)
				append(&parent.children, parse_expression(parser) or_return if parser.tok != ']' else new_node(parser, .None))
			} else if parser.text == ":=" {
				parent.type = .Update
				advance_token(parser)
				append(&parent.children, parse_expression(parser) or_return)
			} else if accept_token(parser, ",") { // m[i, j] is m[j][i], see matrices.odin
				column := new_node(parser, .Index)
				append(&column.children, node, parse_expression(parser) or_return)
				parent.children[0] = column
			}
			expect_token(parser, "]") or_return
		case '(': // o.less(x, y)
			if node.type != .Field && node.type != .Index || current_line(parser) != node.line do return node, true
			parent = new_node(parser, .Func)
			advance_token(parser)
			parent.text = CALLED
			append(&parent.children, node)
			for parser.tok != ')' {
				append(&parent.children, parse_expression(parser) or_return)
				accept_token(parser, ",") or_break
			}
			expect_token(parser, ")") or_return
		case '^':
			parent = new_node(parser, .Behind)
			advance_token(parser)
			append(&parent.children, node)
		case '.':
			advance_token(parser)
			if parser.tok == '(' {
				parent = new_node(parser, .Variant)
				advance_token(parser)
				parent.type_name = parse_type_name(parser) or_return
				expect_token(parser, ")") or_return
				append(&parent.children, node)
				break
			}
			parent = new_node(parser, .Field)
			expect_identifier(parser, "the name of a field") or_return
			append(&parent.children, node)
		case: return node, true
		}
		node = parent
	}
}

// 123 | "text" | name | .name | name(expr, ...) | (expr) | forall ... | exists ...
parse_primary :: proc(parser: ^Clause_Parser) -> (node: ^Ast_Node, ok: bool) {
	if parser.text == "let" do return {}, syntax_error(parser, "an expression. There is no 'let x = e in f' here: give the value a name with 'x := e' on its own line at the beginning of the pred, and use 'x' after that")
	switch parser.tok {
	case '(':
		advance_token(parser)
		node = parse_expression(parser) or_return
	case '{', '[':
		node = new_node(parser, .Literal)
		if parser.tok == '[' do node.type_name = parse_type_name(parser) or_return
		if node.type_name.is_slice do node.type_name = {} // what it is compared with says it too
		expect_token(parser, "{") or_return
		for parser.text != "}" {
			rest := new_node(parser, .Rest)
			is_rest := accept_token(parser, "..")
			append(&node.children, parse_expression(parser) or_return)
			if parser.tok == '=' && parser.op == .None { // [Direction]int{.North = 1}
				set := new_node(parser, .Set)
				advance_token(parser)
				append(&set.children, last(node), parse_expression(parser) or_return)
				node.children[len(node.children)-1] = set
			}
			if is_rest {
				append(&rest.children, last(node))
				node.children[len(node.children)-1] = rest
			}
			accept_token(parser, ",") or_break
		}
		return node, expect_token(parser, "}")
	case '.':
		advance_token(parser)
		node = new_node(parser, .Member)
		expect_identifier(parser, "the name of an enum value") or_return
		return node, true
	case scanner.Int, scanner.Float:
		node = new_node(parser, .Int if parser.tok == scanner.Int else .Float)
		advance_token(parser)
		return node, true
	case scanner.String, scanner.Raw_String, scanner.Char:
		node = new_node(parser, .Rune if parser.tok == scanner.Char else .String)
		advance_token(parser)
		return node, true
	case scanner.Ident:
		if parser.text == "forall" || parser.text == "exists" do return parse_forall(parser)
		if parser.text == "switch" do return parse_switch(parser)
		if (parser.text == "func" || parser.text == "pred") && next_text(parser^) == "(" do return parse_function(parser)
		node = new_node(parser, .Ident)
		line := current_line(parser)
		advance_token(parser)
		if parser.tok != '(' || current_line(parser) != line do return node, true
		node.type = .Func
		advance_token(parser)
		for parser.tok != ')' {
			append(&node.children, parse_expression(parser) or_return)
			accept_token(parser, ",") or_break
		}
	case:
		syntax_error(parser, "an expression")
		return nil, false
	}
	expect_token(parser, ")") or_return
	return node, true
}

// switch expr { case expr, ...: expr case: expr }
parse_switch :: proc(parser: ^Clause_Parser) -> (node: ^Ast_Node, ok: bool) {
	node = new_node(parser, .Switch)
	advance_token(parser)
	outer := parser.in_header
	parser.in_header = true
	append(&node.children, parse_expression(parser) or_return)
	parser.in_header = false
	defer parser.in_header = outer
	expect_token(parser, "{") or_return
	for parser.text != "}" {
		part := new_node(parser, .Case)
		expect_token(parser, "case") or_return
		for parser.text != ":" {
			if first(node).id == .In {
				label := new_node(parser, .Var)
				label.type_name = parse_type_name(parser) or_return
				append(&part.children, label)
			} else do append(&part.children, parse_expression(parser) or_return)
			accept_token(parser, ",") or_break
		}
		expect_token(parser, ":") or_return
		append(&part.children, parse_expression(parser) or_return)
		append(&node.children, part)
	}
	advance_token(parser)
	return node, true
}

parse_lets :: proc(parser: ^Clause_Parser, params: []string, lets: ^[dynamic]^Ast_Node) -> (ok: bool) {
	for parser.tok == scanner.Ident {
		if next_text(parser^) != ":=" do break
		let := new_node(parser, .Let)
		if slice.contains(params, parser.text) {
			tell(.Not_Verified, current_line(parser), "", "'%s' is a parameter already", parser.text)
			return false
		}
		advance_token(parser)
		advance_token(parser)
		append(&let.children, parse_expression(parser) or_return)
		append(lets, let)
		for accept_token(parser, ";") do continue
	}
	return true
}

replace_lets :: proc(node: ^Ast_Node, lets: []^Ast_Node) -> ^Ast_Node {
	node := node
	#reverse for let in lets do node = with_value(node, let.text, first(let))
	return node
}

/*
Puts a value in the place of a name. Where a quantifier, a let or a switch has given the name to something else, it stays. And if one of these
has a name that is in the value, it gets another one first, because the value has to mean the same in there:

	y := x	forall x: int :: x == y		is		forall x_2: int :: x_2 == x
*/
with_value :: proc(node: ^Ast_Node, name: string, value: ^Ast_Node) -> ^Ast_Node {
	if !mentions(node, name) do return node
	if node.type == .Ident && node.text == name do return new_clone(value^)
	if node.type == .Var && node.type_name.name != IN_RANGE do return node // that is a type
	names := names_bound_by(node)
	outer := 1 if node.type == .Let || node.type == .Switch else 0 // so many of the children don't see the new names
	copied := new_clone(node^)
	copied.children = slice.clone_to_dynamic(node.children[:])
	if slice.contains(names, name) {
		for &child in copied.children[:outer] do child = with_value(child, name, value)
		return copied
	}
	for bound in names do if mentions(value, bound) || bound[0] == '#' && mentions(value, bound[1:]) do copied = with_other_name(copied, bound, {node, value})
	for &child in copied.children do child = with_value(child, name, value)
	return copied
}

// The names that mean something new in here. In 'switch x in tree' that is x.
names_bound_by :: proc(node: ^Ast_Node) -> []string {
	names := make([dynamic]string, context.temp_allocator)
	#partial switch node.type {
	case .Forall, .Exists, .Function: for var in variables_of(node) do append(&names, var.text)
	case .Let:             append(&names, node.text)
	case .Switch:          if first(node).id == .In do append(&names, first(first(node)).text)
	}
	return names[:]
}

// The same quantifier, let or switch with another name for one of its variables, that isn't in any of the others
with_other_name :: proc(node: ^Ast_Node, name: string, others: []^Ast_Node) -> ^Ast_Node {
	is_free :: proc(name: string, others: []^Ast_Node) -> bool {
		for other in others do if mentions(other, name) || mentions(other, strings.trim_prefix(name, "#")) do return false
		return true
	}
	new_name := ""
	for i := 2; new_name == "" || !is_free(new_name, others); i += 1 do new_name = fmt.aprintf("%s_%d", name, i)
	copied := new_clone(node^)
	copied.children = slice.clone_to_dynamic(node.children[:])
	other := make_node(.Ident, node.line, new_name)
	#partial switch node.type {
	case .Let:
		copied.text = new_name
		copied.children[1] = with_value(last(node), name, other)
	case .Switch:
		subject := new_clone(first(node)^)
		subject.children = slice.clone_to_dynamic(first(node).children[:])
		subject.children[0], copied.children[0] = other, subject
		for &part in copied.children[1:] do part = with_value(part, name, other)
	case:
		is_new := false // what a variable goes through can only have the ones before it in it
		for &child in copied.children {
			if child.type == .Var && child.text == name && !is_new {
				child, is_new = new_clone(child^), true
				child.text = new_name
			} else if is_new do child = with_value(child, name, other)
		}
	}
	return copied
}

// forall i, j: int, x: ^T :: expr | forall i in a..<b, j in a..=i :: expr, where i in a..<b becomes a <= i && i < b ==> expr. The same for
// exists, with && expr.
// 'forall x in a :: x >= 0 && n > 0' says nothing about n if a is empty.
note_what_is_inside :: proc(parser: ^Clause_Parser, node: ^Ast_Node, elements: []string, body: string) {
	conjuncts := conjuncts_of_node(last(node))
	if len(conjuncts) < 2 || strings.has_prefix(body, "(") && index_of_closing(body) == len(body) - 1 do return
	for part in conjuncts {
		is_about := false
		for var, i in node.children[:len(elements)] do is_about ||= mentions(part, var.text) || elements[i] != "" && mentions(part, elements[i])
		if is_about do continue
		words := words_of_node(part, parser.s.src)
		tell(.Note, node.line, "", "%s is inside of the forall, so it says nothing if there is no '%s'. Put brackets around the forall, or around all that is after the '::'", fmt.tprintf("'%s'", words) if words != "" else "a part of it", node.children[0].text if elements[0] == "" else elements[0])
		return
	}
}

index_of_closing :: proc(text: string) -> int {
	depth := 0
	for c, i in text do switch c {
	case '(', '[', '{': depth += 1
	case ')', ']', '}':
		depth -= 1
		if depth == 0 do return i
	}
	return -1
}

// func(n: Nat) -> Real { 1 / (n + 1) } or pred(x: int) { x > y } where a procedure is wanted
parse_function :: proc(parser: ^Clause_Parser) -> (node: ^Ast_Node, ok: bool) {
	node = new_node(parser, .Function)
	type := parse_procedure_type(parser, &node.children, is_pred = parser.text == "pred") or_return
	expect_token(parser, "{") or_return
	accept_token(parser, "return")
	append(&node.children, parse_expression(parser) or_return)
	node.type_name = type.arguments[len(type.arguments)-1]
	for &var, i in variables_of(node) do var.type_name = type.arguments[i]
	return node, expect_token(parser, "}")
}

parse_forall :: proc(parser: ^Clause_Parser) -> (node: ^Ast_Node, ok: bool) {
	node = new_node(parser, .Forall if parser.text == "forall" else .Exists)
	advance_token(parser)
	elements: [dynamic]string // the name of an element, or an empty one, for each variable
	for {
		first := len(node.children)
		for {
			var := new_node(parser, .Var)
			expect_identifier(parser, "a variable name") or_return
			append(&node.children, var)
			append(&elements, "")
			accept_token(parser, ",") or_break
		}
		if parser.tok == scanner.Ident && parser.text == "in" {
			advance_token(parser)
			low := parse_expression(parser, precedence(.Plus)) or_return
			op := parser^
			high: ^Ast_Node
			if parser.text == "::" || parser.text == "," { // 'x in a' or 'x, i in a': x is a[i]
				if len(node.children) > first + 2 do return {}, syntax_error(parser, "one name for the element and one for the index")
				element := node.children[first]
				if len(node.children) == first + 1 do node.children[first] = make_node(.Var, element.line, fmt.aprintf("#%s", element.text))
				else {
					ordered_remove(&node.children, first)
					pop(&elements)
				}
				elements[first] = element.text
				op.text, high, low = "..<", make_node(.Func, element.line, "len", low), make_node(.Int, element.line, "0")
			} else {
				if len(node.children) > first + 1 do return {}, syntax_error(parser, "a range for each name, like 'i in 0..<n, j in 0..<n'")
				if parser.tok != RANGE || parser.text == ".." do return {}, syntax_error(parser, "'..<' or '..=' for numbers, or '::' if this is all of a slice")
				advance_token(parser)
				high = parse_expression(parser, precedence(.Plus)) or_return
			}
			for var in node.children[first:] {
				var.type_name.name = IN_RANGE
				if op.text != "..<" do var.traversal_flags += {.Inclusive}
				append(&var.children, copy_node(low), copy_node(high))
			}
		} else if parser.text != "::" {
			if parser.text != ":" do return {}, syntax_error(parser, "':' and a type, or 'in' and a range")
			advance_token(parser)
			type := parser^
			name := parse_type_name(parser) or_return
			for var in node.children[first:] {
				var.type_name = name
				append(&var.children, new_node(&type, .Ident))
			}
		}
		accept_token(parser, ",") or_break
	}
	expect_token(parser, "::") or_return
	start := parser.pos
	append(&node.children, parse_expression(parser) or_return)
	count := len(elements)
	if node.type == .Forall do note_what_is_inside(parser, node, elements[:], strings.trim_space(parser.s.src[start:parser.last_end]))
	for var, i in node.children[:count] do for other, j in node.children[:i] do if var.text == other.text || elements[i] != "" && (elements[i] == elements[j] || elements[i] == other.text) || elements[j] == var.text {
		return {}, syntax_error(parser, fmt.tprintf("a name of its own for each variable, and not '%s' for two of them", strings.trim_prefix(var.text, "#")))
	}
	// In 'forall i in i..<n' the range is about the i from outside, so the new one is another one.
	for i in 0..<count {
		name := node.children[i].text
		is_outside := false
		for var in node.children[:i+1] do if var.type_name.name == IN_RANGE do is_outside ||= mentions(var, name) || mentions(var, strings.trim_prefix(name, "#"))
		if is_outside do node = with_other_name(node, name, node.children[:])
	}
	ranges: ^Ast_Node
	for i in 0..<count {
		var := node.children[i]
		if var.type_name.name != IN_RANGE do continue
		if elements[i] != "" {
			element := make_node(.Index, var.line, "[", first(last(var)), make_node(.Ident, var.line, var.text))
			for &child in node.children[i+1:] do child = with_value(child, elements[i], element)
		}
		x := make_node(.Ident, var.line, var.text)
		x.pos = var.pos
		ranges = join_nodes(.And, ranges, join_nodes(.Leq, copy_node(first(var)), x))
		ranges = join_nodes(.And, ranges, join_nodes(.Leq if .Inclusive in var.traversal_flags else .Less, x, copy_node(last(var))))
	}
	body := last(node)
	if ranges != nil {
		if node.type == .Exists do body = join_nodes(.And, ranges, body)
		else if body.id == .Implies {
			condition, then := first(body), last(body)
			body = join_nodes(.Implies, join_nodes(.And, ranges, condition), then)
		} else do body = join_nodes(.Implies, ranges, body)
	}
	node.children[count] = body
	return node, true
}

join_nodes :: proc(op: Node_Id, a, b: ^Ast_Node) -> (node: ^Ast_Node) {
	if a == nil do return b
	node = new(Ast_Node)
	node.type, node.id = .Rel, op
	node.pos, node.line = b.pos, b.line
	node.text = operators[op].text
	append(&node.children, a, b)
	return
}

accept_token :: proc(parser: ^Clause_Parser, text: string) -> (is_there: bool) {
	if parser.text != text do return false
	advance_token(parser)
	return true
}

expect_token :: proc(parser: ^Clause_Parser, text: string) -> (ok: bool) {
	return accept_token(parser, text) || syntax_error(parser, fmt.tprintf("'%s'", text))
}

expect_identifier :: proc(parser: ^Clause_Parser, what: string) -> (ok: bool) {
	if parser.tok != scanner.Ident do return syntax_error(parser, what)
	advance_token(parser)
	return true
}


// What to call a pred that would hide one of the builtins: 'at' and 'old' are the two that can't be used.
rename_of_builtin :: proc(name: string) -> string {
	return "element_at" if name == "at" else "value_before"
}

// size :: func{size_of_int, size_of_slice}, as with proc in Odin: the types of the arguments say which one it is.
parse_group :: proc(parser: ^Clause_Parser, keyword: string) -> (group: ^Pred, ok: bool) {
	group = new(Pred)
	group.name, group.place = parser.text, new_node(parser, .Ident)
	advance_token(parser)
	expect_token(parser, "::") or_return
	expect_token(parser, keyword) or_return
	group.body = new_node(parser, .List)
	expect_token(parser, "{") or_return
	for parser.text != "}" {
		member := new_node(parser, .Ident)
		expect_identifier(parser, fmt.tprintf("the name of a %s", keyword)) or_return
		if accept_token(parser, ".") { // of another package
			member.text = fmt.aprintf("%s.%s", member.text, parser.text)
			expect_identifier(parser, fmt.tprintf("the name of a %s", keyword)) or_return
		}
		append(&group.body.children, member)
		accept_token(parser, ",") or_break
	}
	return group, expect_token(parser, "}")
}

// name :: pred(name: type, ...) { requires expr decreases expr return expr } is true or false, and a func(...) -> type is any other value. What it
// requires has to be so where a clause of the code uses it, see defined.odin. For a lemma it has some value there, and nobody knows which. Before the name there can
// be @(opaque), so that nobody looks inside, or @(abstract), and then there is no body. Axioms and lemmas have clauses in the braces, and a lemma
// also a proof { }. 'name := expr' gives something a name for the rest.
parse_pred :: proc(parser: ^Clause_Parser, keyword := "pred") -> (pred: ^Pred, ok: bool) {
	pred = new(Pred)
	if parser.tok == '@' {
		advance_token(parser)
		expect_token(parser, "(") or_return
		pred.is_opaque, pred.is_abstract = parser.text == "opaque", parser.text == "abstract"
		if !pred.is_opaque && !pred.is_abstract do return {}, syntax_error(parser, "opaque or abstract")
		advance_token(parser)
		expect_token(parser, ")") or_return
	}
	is_function := keyword == "pred" || keyword == "func"
	pred.name = parser.text
	pred.place = new_node(parser, .Ident)
	expect_identifier(parser, "a name") or_return
	expect_token(parser, "::") or_return
	expect_token(parser, keyword) or_return
	pred.is_real = parser.is_real
	if pred.name == "at" || pred.name == "old" {
		// Naming the way out matters: 'at' and 'old' are read as the builtins everywhere a clause can use them, so a
		// pred with that name is never called, and the only symptom is a message about a label or an old value.
		log("%s: a %s can't be called '%s', because that is something built in; give it another name, such as '%s',\n",
			place(current_line(parser)), keyword, pred.name, rename_of_builtin(pred.name))
		return pred, false
	}
	expect_token(parser, "(") or_return
	if parser.text != ")" {
		for {
			is_constant := accept_token(parser, "$")
			append(&pred.params, parser.text)
			append(&pred.types, Type_Name{is_constant = is_constant})
			expect_identifier(parser, "a parameter name") or_return
			if accept_token(parser, ":=") {
				value := parse_expression(parser) or_return
				type := &pred.types[len(pred.types)-1]
				type.name = "int" if value.type == .Int else "bool" if value.text == "true" || value.text == "false" else ""
				if type.name == "" do return {}, syntax_error(parser, fmt.tprintf("a type for '%s', like '%s: Real = 0.5'", pred.params[len(pred.params)-1], pred.params[len(pred.params)-1]))
				pred.defaults[len(pred.params)-1] = value
			} else if parser.tok == ':' {
				advance_token(parser)
				type := parse_type_name(parser) or_return
				#reverse for &other in pred.types {
					if other.name != "" do break
					type.is_constant = other.is_constant
					other = type
					pred.is_polymorphic ||= is_polymorphic(type)
				}
				if accept_token(parser, "=") do pred.defaults[len(pred.params)-1] = parse_expression(parser) or_return
			}
			if len(pred.params)-1 not_in pred.defaults && len(pred.defaults) > 0 do return {}, syntax_error(parser, "a value for this parameter too, because the one before it has one")
			accept_token(parser, ",") or_break
		}
		for type, i in pred.types do if type.name == "" && !type.is_procedure {
			return {}, definition_error(pred, "'%s' has no type in the %s '%s'. Every parameter needs one, like '%s: int', or '%s: $T' if it can be anything", pred.params[i], keyword, pred.name, pred.params[i], pred.params[i])
		}
	}
	expect_token(parser, ")") or_return
	pred.result = {name = "bool"}
	if accept_token(parser, "->") do pred.result = parse_type_name(parser) or_return
	else if keyword == "func" do return {}, syntax_error(parser, "'->' and what the func returns. What is only true or false is a pred")
	if parser.text == "where" {
		advance_token(parser)
		from := parser.pos
		for parser.tok != scanner.EOF && parser.text != "{" do advance_token(parser)
		pred.where_text = strings.trim_space(parser.s.src[from:parser.last_end])
		pred.conditions = parse_conditions(pred.where_text) or_return
	}
	is_truth := pred.result.name == "bool" && is_just_a_name(pred.result)
	if keyword == "func" && is_truth do return {}, definition_error(pred, "'%s' is true or false, so it is a pred and not a func", pred.name)
	if keyword == "pred" && !is_truth do tell(.Note, pred.place.line, "", "'%s' returns %s, so it is a func: '%s :: func(...) -> %s'. A pred is true or false", pred.name, text_of_type_name(pred.result), pred.name, text_of_type_name(pred.result))
	has_no_body := parser.tok == scanner.EOF || starts_item(parser^)
	if is_function && has_no_body != pred.is_abstract do return {}, definition_error(pred, "'%s' is abstract, so it can't have a body" if pred.is_abstract else "'%s' has no body. If nothing should be known about it, it needs an @(abstract) in front of it", pred.name)
	if is_function && has_no_body do return pred, true
	if _, is_clause := clause_type(parser); is_clause do return {}, syntax_error(parser, "'{', because the clauses of a lemma are inside of its braces")
	expect_token(parser, "{") or_return
	if is_function {
		for {
			type, is_clause := clause_type(parser)
			if !is_clause || type != .Requires && type != .Decreases do break
			if type == .Decreases do pred.decreases = parse_list(parser) or_return
			else {
				advance_token(parser)
				pred.requires = join_nodes(.And, pred.requires, parse_whole_clause(parser) or_return)
			}
		}
		lets: [dynamic]^Ast_Node
		parse_lets(parser, pred.params[:], &lets) or_return
		accept_token(parser, "return") // as in Odin, or without it
		pred.body = parse_whole_clause(parser) or_return
		#reverse for let in lets {
			append(&let.children, pred.body)
			pred.body = let
		}
		expect_token(parser, "}") or_return
		pred.recursive = calls(pred.body, pred.name)
		return pred, true
	}
	requires, ensures: ^Ast_Node
	lets: [dynamic]^Ast_Node
	for parser.text != "}" {
		parse_lets(parser, pred.params[:], &lets) or_return
		if parser.text == "}" do break
		start := parser.pos
		type, is_clause := clause_type(parser)
		switch {
		case is_clause && type == .Decreases && keyword == "lemma" && pred.decreases == nil:
			pred.decreases = replace_lets(parse_list(parser) or_return, lets[:])
		case is_clause && (type == .Requires || type == .Ensures):
			advance_token(parser)
			prop := replace_lets(parse_whole_clause(parser) or_return, lets[:])
			if type == .Requires do requires = join_nodes(.And, requires, prop)
			else do ensures = join_nodes(.And, ensures, prop)
		case is_clause && keyword == "lemma" && (type == .Use || type == .Assert):
			advance_token(parser)
			clause := Clause{type = type, line = parser.first_line + strings.count(parser.s.src[:start], "\n"), prop = replace_lets(parse_whole_clause(parser) or_return, lets[:])}
			clause.text = strings.trim_space(parser.s.src[start:len(parser.s.src) if parser.tok == scanner.EOF else parser.pos])
			append(&pred.hints, clause)
		case keyword == "lemma" && parser.text == "proof" && next_text(parser^) == "{":
			advance_token(parser)
			parser.in_proof = true
			parse_proof(parser, pred, &lets, nil) or_return
			parser.in_proof = false
			if parser.text != "}" do return {}, syntax_error(parser, "'}', because the proof is the last part of a lemma")
		case:
			return {}, syntax_error(parser, "requires, ensures, decreases, use, assert, proof or '}'" if keyword == "lemma" else "requires, ensures or '}'")
		}
	}
	if ensures == nil do return {}, syntax_error(parser, fmt.tprintf("an ensures in the %s '%s'", keyword, pred.name))
	expect_token(parser, "}") or_return
	pred.body = join_nodes(.Implies, requires, ensures)
	pred.recursive = calls(pred.body, pred.name)
	return pred, true
}

definition_error :: proc(pred: ^Pred, format: string, arguments: ..any) -> (ok: bool) {
	tell(.Not_Verified, pred.place.line, "", format, ..arguments)
	return false
}

// { use name(...) assert expr if expr { ... } else { ... } }: hints as in the lemma itself, but what is in an 'if' is only about its case. So each
// of them becomes 'case ==> hint', and nothing can leave its case.
parse_proof :: proc(parser: ^Clause_Parser, pred: ^Pred, lets: ^[dynamic]^Ast_Node, in_case: ^Ast_Node) -> (ok: bool) {
	if accept_token(parser, "if") { // the one of an 'else if'
		outer := parser.in_header
		parser.in_header = true
		condition, is_right := parse_expression(parser)
		parser.in_header = outer
		if !is_right do return false
		condition = replace_lets(condition, lets[:])
		parse_proof(parser, pred, lets, join_nodes(.And, copy_of_tree(in_case), copy_of_tree(condition))) or_return
		return !accept_token(parser, "else") || parse_proof(parser, pred, lets, join_nodes(.And, copy_of_tree(in_case), opposite_of(copy_of_tree(condition))))
	}
	expect_token(parser, "{") or_return
	depth := len(lets)
	defer resize(lets, depth) // a name in an 'if' ends with it
	for parser.text != "}" {
		if accept_token(parser, ";") do continue
		known := len(lets)
		parse_lets(parser, pred.params[:], lets) or_return
		// What gets a name in a proof is worth a try where the lemma says that there is something.
		for let, i in lets[known:] do append(&pred.hints, Clause{type = .Witness, line = let.line, text = let.text, prop = replace_lets(first(let), lets[:known + i])})
		if parser.text == "}" do break
		if parser.text == "if" {
			parse_proof(parser, pred, lets, in_case) or_return
			continue
		}
		start, line := parser.pos, current_line(parser)
		type, is_clause := clause_type(parser)
		if !is_clause || type != .Use && type != .Assert do return syntax_error(parser, "use, assert, if or '}'")
		advance_token(parser)
		prop := replace_lets(parse_whole_clause(parser) or_return, lets[:])
		clause := Clause{type = type, line = line, text = strings.trim_space(parser.s.src[start:len(parser.s.src) if parser.tok == scanner.EOF else parser.pos])}
		clause.prop = join_nodes(.Implies, copy_of_tree(in_case), prop) if in_case != nil else prop
		append(&pred.hints, clause)
	}
	return expect_token(parser, "}")
}

// name :: expression | name: type : expression
parse_constant :: proc(parser: ^Clause_Parser) -> (pred: ^Pred, ok: bool) {
	pred = new(Pred)
	pred.name, pred.place, pred.is_constant = parser.text, new_node(parser, .Ident), true
	advance_token(parser)
	if accept_token(parser, ":") {
		pred.result = parse_type_name(parser) or_return
		expect_token(parser, ":") or_return
	} else do expect_token(parser, "::") or_return
	pred.body = parse_whole_clause(parser) or_return
	if pred.result.name == "" do #partial switch pred.body.type {
	case .Int: pred.result.name = "int"
	case .Struct: if base := first(pred.body); base.type == .Ident do pred.result.name = base.text
	}
	return pred, true
}

parse_list :: proc(parser: ^Clause_Parser) -> (list: ^Ast_Node, ok: bool) {
	list = new_node(parser, .List)
	advance_token(parser)
	outer := parser.in_header
	parser.in_header = true
	defer parser.in_header = outer
	for {
		append(&list.children, parse_expression(parser) or_return)
		if !accept_token(parser, ",") do return list, true
	}
}

// name :: struct { ... } and enums and unions. The code doesn't know about them, and the fields can be maps too.
parse_odin_type :: proc(parser: ^Clause_Parser) -> (declaration: Type_Decl, ok: bool) {
	declaration.name = parser.text
	declaration.place = new_node(parser, .Ident)
	start := parser.pos
	for parser.tok != '{' && parser.tok != scanner.EOF do advance_token(parser)
	for depth := 0; parser.tok != scanner.EOF; {
		depth += 1 if parser.tok == '{' else -1 if parser.tok == '}' else 0
		advance_token(parser)
		if depth == 0 do break
	}
	declaration.text = parser.s.src[start:parser.last_end]
	BEFORE :: "package p\n"
	tree, _ := parse_odin("a clause", fmt.aprintf("%s%s\n", BEFORE, declaration.text))
	if tree == nil || len(tree.decls) != 1 do return {}, syntax_error(parser, "a type as in Odin above this")
	declaration.in_odin = tree.decls[0]
	for node in nodes_in(declaration.in_odin) do if type, is_struct := node.derived.(^ast.Struct_Type); is_struct do for field in type.fields.list do for name in field.names {
		from, to := field.type.pos.offset - len(BEFORE), field.type.end.offset - len(BEFORE)
		append(&declaration.fields, Written_Field{plain_name(name), declaration.text[from:to], from, to})
	}
	for node in nodes_in(declaration.in_odin) {
		node.pos.line += declaration.place.line - 2
		node.pos.file, node.pos.offset, node.end.offset = IN_CLAUSE, 0, 0
	}
	make_lists_in_code(declaration.in_odin)
	return declaration, true
}

IN_CLAUSE :: "a clause" // the file of a declaration that isn't in the code

parse_type_definition :: proc(parser: ^Clause_Parser) -> (declaration: Type_Decl, ok: bool) {
	declaration.name = parser.text
	declaration.place = new_node(parser, .Ident)
	expect_identifier(parser, "a name") or_return
	expect_token(parser, "::") or_return
	if parser.text == "type" {
		advance_token(parser)
		return declaration, true
	}
	declaration.is_alias = true
	declaration.alias = parse_type_name(parser) or_return
	return declaration, true
}

// After the word ghost: name: type | name := value | name = value | name += value, and also -= and *=
parse_ghost :: proc(parser: ^Clause_Parser, clause: ^Clause) -> (value: ^Ast_Node, variable: Ghost_Variable, ok: bool) {
	name := new_node(parser, .Ident)
	clause.target = parser.text
	expect_identifier(parser, "the name of a ghost variable") or_return
	op := parser.op
	switch {
	case parser.text == ":": // m: Zahl = 0
		advance_token(parser)
		place := new_node(parser, .Func)
		type := parse_type_name(parser) or_return
		if parser.tok != '=' || parser.op != .None || !is_just_a_name(type) do return {}, {}, syntax_error(parser, "'name := value'")
		advance_token(parser)
		clause.is_new, place.text = true, type.name
		append(&place.children, parse_expression(parser) or_return)
		return place, {}, true
	case parser.text == ":=": clause.is_new = true
	case parser.tok == '=' && op == .None:
	case op == .Plus || op == .Minus || op == .Times:
		advance_token(parser)
		if parser.tok != '=' || parser.op != .None do return {}, {}, syntax_error(parser, "'='")
	case: return {}, {}, syntax_error(parser, "':' and a type, or ':=', '=' or '+=' and a value")
	}
	advance_token(parser)
	value = parse_expression(parser) or_return
	if !clause.is_new && op != .None do value = join_nodes(op, name, value)
	return value, variable, true
}

// a, b: type
declares_ghosts :: proc(parser: ^Clause_Parser, spec: ^Spec, start: int, is_fixed := false) -> (are_declared, ok: bool) {
	before := parser^
	place := new_node(parser, .Ident)
	names, is_list := names_of_ghosts(parser, ":", least = 1)
	if !is_list do return false, true
	type := parse_type_name(parser) or_return
	if parser.tok == '=' && parser.op == .None {
		parser^ = before
		return false, true
	}
	text := parsed_text(parser, start) or_return
	for name in names do append(&spec.ghosts, Ghost_Variable{name = name, place = place, type = type, text = text, is_fixed = is_fixed})
	return true, true
}

names_of_ghosts :: proc(parser: ^Clause_Parser, until: string, least := 2) -> (names: []string, is_list: bool) {
	ahead := parser^
	found: [dynamic]string
	for ahead.tok == scanner.Ident {
		append(&found, ahead.text)
		advance_token(&ahead)
		if ahead.text != "," do break
		advance_token(&ahead)
	}
	if len(found) < least || ahead.text != until do return
	advance_token(&ahead)
	parser^ = ahead
	return found[:], true
}

// name | ^type | []type | [number]type | map[int]type | proc(name: type, ...) -> type, and the name can be $T or name(type, ...)
parse_type_name :: proc(parser: ^Clause_Parser) -> (type: Type_Name, ok: bool) {
	switch parser.tok {
	case '[':
		advance_token(parser)
		type.is_counted = accept_token(parser, "?")
		type.is_slice = parser.tok == ']' && !type.is_counted
		if accept_token(parser, "$") {
			type.counted_by = parser.text
			expect_identifier(parser, "a name for the length") or_return
		} else if !type.is_slice && !type.is_counted do type.length = parse_expression(parser) or_return
		expect_token(parser, "]") or_return
	case scanner.Ident:
		if parser.text == "proc" do return parse_procedure_type(parser)
		if parser.text != "map" do break
		type.is_map = true
		advance_token(parser)
		expect_token(parser, "[") or_return
		key := parse_type_name(parser) or_return
		if text_of_type_name(key) != "int" do type.key = new_clone(key)
		expect_token(parser, "]") or_return
	}
	type.is_pointer = accept_token(parser, "^")
	if parser.tok == '[' || parser.text == "map" || parser.text == "^" {
		type.inside = new_clone(parse_type_name(parser) or_return)
		type.name = text_of_type_name(type.inside^)
		return type, true
	}
	type.is_polymorphic = accept_token(parser, "$")
	type.name = parser.text
	line := current_line(parser)
	expect_identifier(parser, "a type") or_return
	if type.is_polymorphic && accept_token(parser, "/") do type.specialization = new_clone(parse_type_name(parser) or_return)
	if parser.tok != '(' || current_line(parser) != line do return type, true
	advance_token(parser)
	arguments: [dynamic]Type_Name
	for {
		append(&arguments, parse_type_name(parser) or_return)
		accept_token(parser, ",") or_break
	}
	type.arguments = arguments[:]
	return type, expect_token(parser, ")")
}

parse_procedure_type :: proc(parser: ^Clause_Parser, names: ^[dynamic]^Ast_Node = nil, is_pred := false) -> (type: Type_Name, ok: bool) {
	advance_token(parser)
	expect_token(parser, "(") or_return
	arguments: [dynamic]Type_Name
	first := 0
	for parser.tok != ')' {
		if names != nil do append(names, new_node(parser, .Var))
		expect_identifier(parser, "a parameter name") or_return
		append(&arguments, Type_Name{})
		if accept_token(parser, ":") {
			parameter := parse_type_name(parser) or_return
			for &argument in arguments[first:] do argument = parameter
			first = len(arguments)
		}
		accept_token(parser, ",") or_break
	}
	if first != len(arguments) do return {}, syntax_error(parser, "a type for every procedure parameter, like 'proc(a, b: int) -> bool'")
	expect_token(parser, ")") or_return
	if is_pred do append(&arguments, Type_Name{name = "bool"})
	else {
		expect_token(parser, "->") or_return
		append(&arguments, parse_type_name(parser) or_return)
	}
	return {name = "proc", is_procedure = true, arguments = arguments[:]}, true
}

is_polymorphic :: proc(type: Type_Name) -> bool {
	for argument in type.arguments do if is_polymorphic(argument) do return true
	return type.is_polymorphic || type.is_constant || type.counted_by != "" || type.inside != nil && is_polymorphic(type.inside^) || type.key != nil && is_polymorphic(type.key^)
}

calls :: proc(node: ^Ast_Node, name: string) -> bool {
	if is_call(node) && node.text == name do return true
	for child in node.children do if calls(child, name) do return true
	return false
}

starts_item :: proc(parser: Clause_Parser) -> bool {
	parser := parser
	if _, is_clause := clause_type(&parser); is_clause do return true
	return definition_type(parser) != ""
}

definition_type :: proc(parser: Clause_Parser) -> string {
	parser := parser
	if parser.tok == '@' {
		for parser.tok != ')' && parser.tok != scanner.EOF do advance_token(&parser)
		advance_token(&parser)
	}
	if parser.tok != scanner.Ident do return ""
	if parser.text == "import" do return "import"
	advance_token(&parser)
	if parser.text == ":" {
		advance_token(&parser)
		if _, ok := parse_type_name(&parser); !ok || parser.text != ":" do return ""
		return "constant"
	}
	if parser.text != "::" do return ""
	advance_token(&parser)
	switch parser.text {
	case "pred", "func", "type", "axiom", "lemma", "proc": return parser.text
	case "map", "^", "[": return "type"
	case "struct", "enum", "union": return "Odin"
	}
	return "constant"
}

clause_type :: proc(parser: ^Clause_Parser) -> (type: Clause_Type, ok: bool) {
	@(static, rodata) words := [Clause_Type]string{
		.Requires = "requires", .Ensures = "ensures", .Invariant = "invariant", .Assert = "assert", .Label = "label",
		.Use = "use", .Decreases = "decreases", .Trusted = "trusted", .Ghost = "ghost", .Where = "where", .Modifies = "modifies", .Witness = "witness",
	}
	if parser.tok == scanner.Ident do for word, type in words do if word == parser.text do return type, true
	return
}

// After a line with @Verif the next ones of the same comment don't need it, if they begin like a clause: whoever writes '// ensures x > 0' there
// wants it to be proved.
parse_spec :: proc(comments: ^ast.Comment_Group) -> (spec: Spec) {
	is_inside, is_real := false, false
	for comment in comments.list {
		src := strings.trim_space(comment.text)
		is_block := strings.has_prefix(src, "/*")
		src = src[2:len(src)-2] if is_block else src[2:]
		src = strings.trim_left_space(src)
		real_first := strings.has_prefix(src, "@Real ")
		if real_first do src = strings.trim_left_space(src[len("@Real "):])
		if !strings.has_prefix(src, "@Verif") || len(src) > len("@Verif") && is_part_of_name(src[len("@Verif")]) {
			parser := make_parser(src, comment.pos.line)
			advance_token(&parser)
			if _, is_clause := clause_type(&parser); is_inside && !is_block && is_clause do parse_clauses(&spec, src, comment.pos.line, is_real)
			continue
		}
		src = src[len("@Verif"):] // never a copy: words_of_node() finds the words of a node by where they are
		is_inside, is_real = !is_block, real_first && strings.trim_space(src) == "" || strings.trim_space(src) == "@Real"
		skipped := comment.text[:strings.index(comment.text, "@Verif")]
		parse_clauses(&spec, src, comment.pos.line + strings.count(skipped, "\n"), real_first)
	}
	return
}

is_part_of_name :: proc(b: byte) -> bool { return b == '_' || b >= 'a' && b <= 'z' || b >= 'A' && b <= 'Z' || b >= '0' && b <= '9' || b >= 0x80 }

make_parser :: proc(src: string, line: int) -> (parser: Clause_Parser) {
	parser.first_line = line
	scanner.init(&parser.s, src, "")
	parser.s.error = proc(s: ^scanner.Scanner, message: string) {}
	parser.s.flags -= {.Scan_Floats} // or it takes the 0. from 0..<n
	if source := source_of(line); source != nil do parser.imports = source.imports
	return
}

// A clause that 1prover makes itself, or nil if it can't be one. Its names can start with a '#', which nobody else can write.
clause_from :: proc(state: ^State, line: int, text: string) -> ^Ast_Node {
	be_quiet()
	parser := make_parser(strings.clone(text), line)
	parser.s.is_ident_rune = proc(ch: rune, i: int) -> bool {
		return ch == '_' || ch == '#' || unicode.is_letter(ch) || i > 0 && unicode.is_digit(ch)
	}
	advance_token(&parser)
	node, ok := parse_whole_clause(&parser)
	if !ok || parser.tok != scanner.EOF do return nil
	locals: Local_Names
	for binding in state.env do locals[binding.name] = binding.value.kind == .Procedure
	rename_node(node, source_of(line), &locals)
	return node
}

code_of :: proc(node: ^ast.Node) -> string {
	from, to, own := node.pos.offset, node.end.offset, len(verifier.file.src)
	return verifier.file.src[from:min(to, own)] if from < own else made_code[from - own:to - own]
}

parse_clauses :: proc(spec: ^Spec, src: string, line: int, is_real := false) {
	if options.log_clauses do log_line("%v", strings.trim_space(src))
	ep := make_parser(src, line)
	ep.is_real = is_real
	advance_token(&ep)
	if ep.tok == '@' && next_text(ep) == REAL_MARK[1:] {
		ep.is_real = true
		advance_token(&ep)
		advance_token(&ep)
	}
	if ep.tok != scanner.EOF && !starts_item(ep) {
		spec.broken = true
		syntax_error(&ep, "requires, ensures, invariant, decreases, assert, use, label, trusted, a pred, a func, a type, an axiom or a lemma")
	}
	for ep.tok != scanner.EOF {
		if !starts_item(ep) {
			advance_token(&ep)
			continue
		}
		kind := definition_type(ep)
		if kind == "constant" && spec.broken { // or it is only the end of something else
			advance_token(&ep)
			continue
		}
		if !(parse_clause(&ep, spec) if kind == "" else parse_definition(&ep, spec, kind)) do spec.broken = true
	}
}

parsed_text :: proc(parser: ^Clause_Parser, start: int) -> (text: string, ok: bool) {
	if parser.tok != scanner.EOF && !starts_item(parser^) do return "", syntax_error(parser, "an operator or end of clause")
	return strings.trim_space(parser.s.src[start:parser.last_end]), true
}

parse_definition :: proc(parser: ^Clause_Parser, spec: ^Spec, kind: string) -> (ok: bool) {
	start := parser.pos
	switch kind {
	case "import":
		advance_token(parser)
		if parser.tok == scanner.Ident do advance_token(parser)
		if parser.tok != scanner.String do return syntax_error(parser, "the path of a package")
		advance_token(parser)
		parsed_text(parser, start) or_return
	case "Odin":
		type := parse_odin_type(parser) or_return
		type.text = parsed_text(parser, start) or_return
		append(&spec.types, type)
	case "proc":
		for parser.text != "proc" do advance_token(parser)
		return syntax_error(parser, "pred, func, lemma, axiom or contract, because code belongs into an .odin file")
	case "type":
		type := parse_type_definition(parser) or_return
		type.text = parsed_text(parser, start) or_return
		append(&spec.types, type)
	case "constant":
		pred := parse_constant(parser) or_return
		pred.text = parsed_text(parser, start) or_return
		append(&spec.preds, pred)
	case:
		ahead := parser^
		for _ in 0..<3 do advance_token(&ahead) // name :: pred
		if ahead.text == "{" {
			if kind == "axiom" do return syntax_error(&ahead, "'('")
			group := parse_group(parser, kind) or_return
			group.text = parsed_text(parser, start) or_return
			append(&spec.groups, group)
			return true
		}
		pred := parse_pred(parser, kind) or_return
		if kind != "pred" && kind != "func" && pred.recursive do return syntax_error(parser, fmt.tprintf("what the %s says, without using itself", kind))
		pred.is_opaque &&= pred.body != nil
		pred.text = parsed_text(parser, start) or_return
		if options.log_trees && pred.body != nil do print_ast(pred.body)
		append(&spec.preds if kind == "pred" || kind == "func" else &spec.axioms if kind == "axiom" else &spec.lemmas, pred)
	}
	return true
}

// What is after 'where'
parse_conditions :: proc(text: string) -> (conditions: []^ast.Expr, ok: bool) {
	tree, _ := parse_odin("where", fmt.aprintf("package p\nx :: where_clauses(%s)\n", strings.trim_space(text)))
	if tree == nil do return
	return tree.decls[0].derived_stmt.(^ast.Value_Decl).values[0].derived_expr.(^ast.Call_Expr).args, true
}

parse_clause :: proc(parser: ^Clause_Parser, spec: ^Spec) -> (ok: bool) {
	start := parser.pos
	clause := Clause{line = current_line(parser), source = parser.s.src}
	clause.type, _ = clause_type(parser)
	if clause.type != .Decreases && clause.type != .Modifies do advance_token(parser)
	#partial switch clause.type {
	case .Trusted:
	case .Decreases, .Modifies: clause.prop = parse_list(parser) or_return
	case .Where:
		from := parser.pos
		for parser.tok != scanner.EOF && !starts_item(parser^) do advance_token(parser)
		clause.conditions = parse_conditions(parser.s.src[from:parser.last_end]) or_return
	case .Label:
		clause.target = parser.text
		expect_identifier(parser, "a name") or_return
	case .Witness:
		if declares_ghosts(parser, spec, start, is_fixed = true) or_return do return true
		variable: Ghost_Variable
		clause.prop, variable = parse_ghost(parser, &clause) or_return
		return syntax_error(parser, "'witness name: type'. It stays what it is, and 'ghost' is for what changes")
	case .Ghost:
		if declares_ghosts(parser, spec, start) or_return do return true
		variable: Ghost_Variable
		if names, is_list := names_of_ghosts(parser, ":="); is_list { // a, b := x, y
			for name, i in names {
				if i > 0 do expect_token(parser, ",") or_return
				one, from := clause, parser.pos
				one.target, one.is_new = name, true
				one.prop = parse_whole_clause(parser) or_return
				one.text = fmt.aprintf("ghost %s := %s", name, strings.trim_space(parser.s.src[from:parser.last_end]))
				append(&spec.clauses, one)
			}
			return true
		}
		clause.prop, variable = parse_ghost(parser, &clause) or_return
	case: clause.prop = parse_whole_clause(parser) or_return
	}
	clause.text = parsed_text(parser, start) or_return
	if options.log_trees && clause.prop != nil do print_ast(clause.prop)
	#partial switch clause.type {
	case .Requires, .Ensures, .Invariant: append_parts(spec, clause, clause.text)
	case:
		if clause.prop != nil do clause.text = marked_text(clause.text, clause.prop)
		append(&spec.clauses, clause)
	}
	return true
}

// 'ensures a && b' is the same as 'ensures a ensures b', and if one of them is wrong then only that is printed.
append_parts :: proc(spec: ^Spec, clause: Clause, text: string) {
	if clause.prop.id != .And || .Range in clause.prop.traversal_flags || words_of_node(first(clause.prop), text) == "" || words_of_node(last(clause.prop), text) == "" {
		one := clause
		one.text = marked_text(clause.text, clause.prop)
		append(&spec.clauses, one)
		return
	}
	for part in ([2]^Ast_Node{first(clause.prop), last(clause.prop)}) {
		one := clause
		one.prop = part
		one.line = part.line
		one.text = fmt.aprintf("%s %s", text[:strings.index_any(text, " \t\r\n(")], words_of_node(part, text))
		append_parts(spec, one, text)
	}
}

// Whatever says that a clause is exact, its text says it too, with brackets.
marked_text :: proc(text: string, node: ^Ast_Node) -> string {
	if .Real not_in node.traversal_flags || strings.contains(text, REAL_MARK) do return text
	at := strings.index_any(text, " \t\r\n(")
	return fmt.aprintf("%s %s(%s)", text[:at], REAL_MARK, strings.trim_space(text[at:]))
}

words_of_node :: proc(node: ^Ast_Node, text: string) -> string {
	from, to := len(text), 0
	for part in nodes_in(node) {
		start := int(uintptr(raw_data(part.text))) - int(uintptr(raw_data(text)))
		if len(part.text) == 0 || start < 0 || start + len(part.text) > len(text) do continue
		from, to = min(from, start), max(to, start + len(part.text))
	}
	if from >= to do return ""
	open, missing := 0, 0
	for c in text[from:to] do switch c {
	case '(', '[', '{': open += 1
	case ')', ']', '}':
		if open == 0 do missing += 1
		else do open -= 1
	}
	for ; missing > 0 && from > 0; from -= 1 do if text[from-1] == '(' || text[from-1] == '[' do missing -= 1
	for ; open > 0 && to < len(text); to += 1 do if text[to] == ')' || text[to] == ']' || text[to] == '}' do open -= 1
	return text[from:to]
}

has_verif :: proc(comments: ^ast.Comment_Group) -> bool { for comment in comments.list do if strings.contains(comment.text, "@Verif") do return true; return false }

comments_above :: proc(file: ^ast.File, line: int) -> ^ast.Comment_Group {
	nearest: ^ast.Comment_Group
	for comments in file.comments {
		if comments.list[0].pos.line >= line do break
		nearest = comments
	}
	if nearest == nil do return nil
	last := nearest.list[len(nearest.list)-1]
	return nearest if last.pos.line + strings.count(last.text, "\n") + 1 == line else nil
}
