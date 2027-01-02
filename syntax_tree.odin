package main

import "core:fmt"
import "core:odin/ast"
import "core:odin/tokenizer"
import "core:slice"
import "core:strings"
import "z3"

Node_Type :: enum {
	None,
	Rel,
	Func,
	Ident,
	Int,
	Float,
	Index,  // children: the array, the index
	Part,   // children: the slice, where it begins, where it ends, an empty one for what isn't written
	String,
	Rune,
	Forall, // children: a Var for each variable, the body
	Exists, // the same
	Function, // the same, and its type_name is what it returns: func(n: Nat) -> Real { 1 / (n + 1) }
	Var,    // child: its type
	Field,  // child: what it is a field of
	If,     // children: the condition, the value if it is true, the other value
	Member, // of an enum, without its name
	Update, // children: a map, the key, its new value
	Struct, // children: a type or a struct, the values of its fields
	Set,    // child: the value of the field in a Struct
	Address, // child: the struct that it points to
	List,   // children: what gets smaller, the first ones matter most
	Literal, // children: the values in a {...} without a type
	Behind, // child^
	Variant, // child.(type), its type_name
	Convert, // child: the value of a transmute, the type is its type_name
	Rest,   // child: a slice, as in {a, ..x}
	Let,    // children: what the name stands for, the expression that it is used in
	Switch, // children: the value, a Case for each case
	Case,   // children: the values, the expression, only that one if it is for all others
}

Node_Id :: enum {
	None,
	Implies,
	Or, And,
	Eq, Neq, Geq, Gtr, Leq, Less,
	Plus, Minus, Bit_Or, Bit_Xor, In, Not_In,
	Times, Divide, Modulo, Mod_Floor, Bit_And, Bit_And_Not, Shift_Left, Shift_Right,
	Neg, Bit_Not, Not,
}

Operator :: struct {
	text: string,
	precedence: int,
	token: tokenizer.Token_Kind,
}

SINGLE :: 7

@(rodata)
operators := [Node_Id]Operator{
	.None        = {},
	.Implies     = {"==>", 1, .Cmp_Or},
	.Or          = {"||", 2, .Cmp_Or},
	.And         = {"&&", 3, .Cmp_And},
	.Eq          = {"==", 4, .Cmp_Eq},
	.Neq         = {"!=", 4, .Not_Eq},
	.Geq         = {">=", 4, .Gt_Eq},
	.Gtr         = {">", 4, .Gt},
	.Leq         = {"<=", 4, .Lt_Eq},
	.Less        = {"<", 4, .Lt},
	.Plus        = {"+", 5, .Add},
	.Minus       = {"-", 5, .Sub},
	.Bit_Or      = {"|", 5, .Or},
	.Bit_Xor     = {"~", 5, .Xor},
	.In          = {"in", 5, .In},
	.Not_In      = {"not_in", 5, .Not_In},
	.Times       = {"*", 6, .Mul},
	.Divide      = {"/", 6, .Quo},
	.Modulo      = {"%", 6, .Mod},
	.Mod_Floor   = {"%%", 6, .Mod_Mod},
	.Bit_And     = {"&", 6, .And},
	.Bit_And_Not = {"&~", 6, .And_Not},
	.Shift_Left  = {"<<", 6, .Shl},
	.Shift_Right = {">>", 6, .Shr},
	.Neg         = {"-", SINGLE, .Sub},
	.Bit_Not     = {"~", SINGLE, .Xor},
	.Not         = {"!", SINGLE, .Not},
}

precedence :: proc(op: Node_Id) -> int { return operators[op].precedence }

Traversal_Flag :: enum {
	Seen,
	Renamed,
	Global,
	Range,
	Inclusive,
	Real, // inside of a #Real: what is calculated here is exact, see reals.odin
	As_Real, // and this is all of it, so its value is a Real
	Least, // of a recursive set as a measure, see least_steps()
}

Traversal_Flags :: distinct bit_set[Traversal_Flag; u64]

Ast_Node :: struct {
	type: Node_Type,
	id: Node_Id,
	type_name: Type_Name,
	text: string,
	pos, line: int,
	traversal_flags: Traversal_Flags,
	children: [dynamic]^Ast_Node,
	meanings: []^Pred,
}

Clause_Type :: enum {
	Requires,
	Ensures,
	Invariant,
	Assert,
	Label,
	Use,
	Decreases,
	Trusted,
	Ghost,
	Where,
	Modifies,
	Witness,
}

Clause :: struct {
	type: Clause_Type,
	prop: ^Ast_Node,
	text, source: string,
	line: int,
	is_off: bool,
	target: string,
	conditions: []^ast.Expr,
	is_new: bool,
	follows: bool, // from another clause, so it has to be proved, but a call doesn't need it
}

// name :: pred(params) { body }, and axioms and lemmas, where the body is what they say: requires ==> ensures
Pred :: struct {
	name: string,
	place: ^Ast_Node,
	text: string,
	params: [dynamic]string,
	types: [dynamic]Type_Name,
	defaults: map[int]^Ast_Node, // n: int = 3, by the number of the parameter
	result: Type_Name,
	body, decreases, requires: ^Ast_Node,
	hints: [dynamic]Clause,
	conditions: []^ast.Expr, // where intrinsics.type_is_integer(T)
	where_text: string,
	is_built_in, is_opaque, is_abstract: bool,
	is_constant: bool, // name :: expression
	is_real: bool, // in an @Verif @Real
	has_variables: bool, // of the package, or a pred in it has some. So its value isn't only about its arguments
	using declared: Declared_Pred,
	using copies: Pred_Copies,
}

Declared_Pred :: struct {
	declaration, open_declaration, closed_declaration: ^z3.Func_Decl,
	is_set: bool,
	steps, next, least: ^z3.Func_Decl,
	columns: [dynamic]string, // of the heap, behind all other parameters, see find_columns()
	lengths: [dynamic]int, // the slices whose lengths are parameters too, after the ones that are written there
	param_types: []^Type,
	result_type: ^Type,
	result_range: Range, // a '-> T' gives an int if T is int, and an exact number if T is Nat
	uses, group: [dynamic]^Pred,
	called: [dynamic]^Ast_Node, // the procedures that it gets and calls, see called_in()
	frames: [dynamic]Frame,
	visits: ^Pred, // which nodes it looks at, see add_visits()
	walks: int, // of the one that says this: the parameter that goes from node to node, or -1
	only_if_true: bool, // visits() of a pred with an exists only knows what was read for a witness
	shrinking: int, // the param that gets smaller, a pointer or an integer
	can_stay, recursive, failed: bool,
	why_failed: Failure,
	is_natural, is_positive, is_an_int: bool,
	grows_with: []int, // the parameters n with f(a, n - 1) <= f(a, n)
	only_natural: bool,
	parameters: []Term,
	formula: Term,
	opened: struct { args: []Term, body: Term }, // where the calls in it aren't opened
}

Pred_Copies :: struct {
	instances: [dynamic]^Pred,
	original: ^Pred,
	type_names: map[string]^Type,
	procedures: []Value,
	is_polymorphic: bool,
}

Type_Name :: struct {
	name: string,
	is_slice, is_pointer: bool,
	is_map: bool, // map[key]name
	key: ^Type_Name, // of the map, if it isn't an int
	is_counted: bool, // [?]name
	is_elements: bool, // what a recursive pred gets for a slice, its length is a parameter of its own
	is_polymorphic: bool, // $name
	specialization: ^Type_Name, // $name/[]$E
	counted_by: string, // [$N]name
	is_constant: bool, // $N: int and $T: typeid
	is_procedure: bool, // proc(...) -> type, the name is "proc" and the last of the arguments is the type of the result
	length: ^Ast_Node, // [length]name
	arguments: []Type_Name, // name(type, ...)
	inside: ^Type_Name, // of the slice, array, map or pointer if that is another one of these, as in [][]name. The name is its text then.
}

is_just_a_name :: proc(type: Type_Name) -> bool {
	return !type.is_pointer && !type.is_slice && !type.is_map && !type.is_elements && !type.is_procedure && type.length == nil
}

Written_Field :: struct {
	name, type: string,
	from, to: int, // where the type is in the text
}

Type_Decl :: struct {
	name: string,
	place: ^Ast_Node,
	text: string,
	is_alias: bool,
	alias: Type_Name,
	in_odin: ^ast.Stmt,
	fields: [dynamic]Written_Field, // of a struct
}

Definitions :: struct {
	preds: [dynamic]^Pred,
	groups: [dynamic]^Pred, // name :: pred{a, b}, where the body is the list of these
	types: [dynamic]Type_Decl,
	axioms, lemmas: [dynamic]^Pred,
	ghosts: [dynamic]Ghost_Variable,
	type_invariants: [dynamic]Type_Invariant,
}

Ghost_Variable :: struct {
	name: string,
	type: Type_Name,
	place: ^Ast_Node,
	text: string,
	is_fixed: bool, // witness, see ghosts.odin
}

Type_Invariant :: struct {
	name: string,
	clauses: []Clause,
}

add_definitions :: proc(definitions: ^Definitions, more: Definitions) {
	append(&definitions.preds, ..more.preds[:])
	append(&definitions.groups, ..more.groups[:])
	append(&definitions.types, ..more.types[:])
	append(&definitions.axioms, ..more.axioms[:])
	append(&definitions.lemmas, ..more.lemmas[:])
	append(&definitions.ghosts, ..more.ghosts[:])
	append(&definitions.type_invariants, ..more.type_invariants[:])
}

Named :: struct {
	name, text: string,
	line: int,
	kind: enum {Axiom, Lemma, Type, Ghost, Pred},
}

all_named :: proc(definitions: ^Definitions) -> []Named {
	all: [dynamic]Named
	for axiom in definitions.axioms do append(&all, Named{axiom.name, whole_text(axiom), axiom.place.line, .Axiom})
	for lemma in definitions.lemmas do append(&all, Named{lemma.name, whole_text(lemma), lemma.place.line, .Lemma})
	for type in definitions.types do append(&all, Named{type.name, type.text, type.place.line, .Type})
	for ghost in definitions.ghosts do append(&all, Named{ghost.name, ghost.text, ghost.place.line, .Ghost})
	for list in ([2][]^Pred{definitions.preds[:], definitions.groups[:]}) do for pred in list do if pred.original == nil do append(&all, Named{pred.name, whole_text(pred), pred.place.line, .Pred})
	return all[:]
}

// The same words mean something else in an @Verif @Real.
whole_text :: proc(pred: ^Pred) -> string { return fmt.aprintf("@Real %s", pred.text) if pred.is_real else pred.text }

value_decls :: proc() -> []^ast.Value_Decl {
	found := make([dynamic]^ast.Value_Decl, context.temp_allocator)
	for declaration in verifier.file.decls do if value_decl, is_one := declaration.derived_stmt.(^ast.Value_Decl); is_one do append(&found, value_decl)
	return found[:]
}

Spec :: struct {
	clauses: [dynamic]Clause,
	using definitions: Definitions,
	broken: bool,
}

nodes_in :: proc{nodes_in_clause, nodes_in_code}
first :: proc(node: ^Ast_Node) -> ^Ast_Node { return node.children[0] }
last :: proc(node: ^Ast_Node) -> ^Ast_Node { return node.children[len(node.children)-1] }
variables_of :: proc(node: ^Ast_Node) -> []^Ast_Node { return node.children[:len(node.children)-1] }
CALLED :: "()" // The first of its children is what is called: o.less(x, y)
is_call :: proc(node: ^Ast_Node) -> bool { return node.type == .Func && node.id == .None }
is_recursive_call :: proc(node: ^Ast_Node) -> bool { return is_call(node) && len(node.meanings) == 1 && node.meanings[0].recursive }

copy_node :: proc(node: ^Ast_Node) -> ^Ast_Node {
	copied := new_clone(node^)
	copied.children = slice.clone_to_dynamic(node.children[:])
	return copied
}

copy_of_tree :: proc(node: ^Ast_Node) -> ^Ast_Node {
	if node == nil do return nil
	copied := copy_node(node)
	for &child in copied.children do child = copy_of_tree(child)
	return copied
}

make_node :: proc(type: Node_Type, line: int, text: string, children: ..^Ast_Node) -> ^Ast_Node {
	node := new_clone(Ast_Node{type = type, line = line, text = text})
	append(&node.children, ..children)
	return node
}

opposite_of :: proc(node: ^Ast_Node) -> ^Ast_Node {
	opposite := make_node(.Rel, node.line, operators[.Not].text, node)
	opposite.id = .Not
	return opposite
}

make_call :: proc(line: int, text: string, names: []string) -> ^Ast_Node {
	node := make_node(.Func, line, text)
	for name in names do append(&node.children, make_node(.Ident, line, name))
	return node
}

nodes_in_clause :: proc(node: ^Ast_Node) -> []^Ast_Node {
	add :: proc(nodes: ^[dynamic]^Ast_Node, node: ^Ast_Node) {
		append(nodes, node)
		for child in node.children do add(nodes, child)
	}
	nodes: [dynamic]^Ast_Node
	if node != nil do add(&nodes, node)
	return nodes[:]
}

// A copy of the tree. change() can make something else out of each node, and returns true if its children are right already.
rewritten :: proc(node: ^Ast_Node, data: ^$T, change: proc(data: ^T, node: ^Ast_Node) -> (is_done: bool)) -> ^Ast_Node {
	copied := new_clone(node^)
	if change(data, copied) do return copied
	children := copied.children
	copied.children = make([dynamic]^Ast_Node, 0, len(children))
	for child in children do append(&copied.children, rewritten(child, data, change))
	return copied
}

// Shows a node and everything inside of it to visit(), which returns false if it doesn't want to see what is inside.
walk :: proc(node: ^ast.Node, data: ^$T, visit: proc(data: ^T, node: ^ast.Node) -> (go_on: bool)) {
	Walk :: struct {
		data: ^T,
		visit: proc(data: ^T, node: ^ast.Node) -> bool,
	}
	walk := Walk{data, visit}
	visitor := ast.Visitor{data = &walk, visit = proc(visitor: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
		walk := cast(^Walk)visitor.data
		return visitor if node != nil && walk.visit(walk.data, node) else nil
	}}
	if node != nil do ast.walk(&visitor, node)
}

nodes_in_code :: proc(node: ^ast.Node) -> []^ast.Node {
	nodes: [dynamic]^ast.Node
	walk(node, &nodes, proc(nodes: ^[dynamic]^ast.Node, node: ^ast.Node) -> bool {
		append(nodes, node)
		return true
	})
	return nodes[:]
}

find_all :: proc(node: ^ast.Node, $T: typeid) -> []T {
	found: [dynamic]T
	for part in nodes_in(node) do if one, is_one := part.derived.(T); is_one do append(&found, one)
	return found[:]
}

conjuncts_of_node :: proc(node: ^Ast_Node) -> []^Ast_Node {
	if node.id != .And do return slice.clone([]^Ast_Node{node})
	return slice.concatenate([][]^Ast_Node{conjuncts_of_node(first(node)), conjuncts_of_node(last(node))})
}

has_node :: proc(node: ^Ast_Node, type: Node_Type) -> bool { for part in nodes_in(node) do if part.type == type do return true; return false }

with_bodies_of_preds :: proc(node: ^Ast_Node, depth := 3) -> ^Ast_Node {
	depth := depth
	return rewritten(node, &depth, proc(depth: ^int, node: ^Ast_Node) -> bool {
		if !is_call(node) || depth^ == 0 || len(node.meanings) != 1 || node.meanings[0].recursive || node.meanings[0].body == nil do return false
		filled := with_arguments(node.meanings[0].body, node.meanings[0], node.children[:])
		if filled != nil do node^ = with_bodies_of_preds(filled, depth^ - 1)^
		return filled != nil
	})
}

// Something from inside of the pred, as it is for these arguments
with_arguments :: proc(node: ^Ast_Node, pred: ^Pred, arguments: []^Ast_Node) -> ^Ast_Node {
	Filling :: struct { pred: ^Pred, arguments: []^Ast_Node, bound: [dynamic]string }
	filling := Filling{pred = pred, arguments = arguments}
	for part in nodes_in(node) {
		if part.type == .Set || part.type == .Case do return nil
		if part.type == .Var do append(&filling.bound, part.text)
	}
	return rewritten(node, &filling, proc(filling: ^Filling, node: ^Ast_Node) -> bool {
		if node.type != .Ident && node.type != .Var do return false
		if slice.contains(filling.bound[:], node.text) do node.text = fmt.aprintf("#%s", node.text)
		else if i, is_param := slice.linear_search(filling.pred.params[:], node.text); is_param && i < len(filling.arguments) {
			node^ = filling.arguments[i]^
			return true
		}
		return false
	})
}

text_of_node :: proc(node: ^Ast_Node) -> string {
	for clause in verifier.theorem.spec.clauses {
		if clause.prop == node do return strings.trim_space(strings.trim_prefix(strings.trim_prefix(clause.text, "ensures"), "requires"))
		if words := words_of_node(node, clause.source); words != "" && !mentions_package_variable(node) do return words
	}
	if mentions_package_variable(node) do return without_marks(text_of_new_node(node)) // these names aren't from the source any more
	words, new := words_of_node(node, verifier.file.src), text_of_new_node(node)
	return words if words != "" && (!strings.contains(words, "\n") || is_same_code(words, new)) else new // its parts can come from different places
}

mentions_package_variable :: proc(node: ^Ast_Node) -> bool {
	for part in nodes_in(node) do if is_package_variable(part.text) do return true
	return false
}

is_same_code :: proc(a, b: string) -> bool {
	without :: proc(text: string) -> string {
		b := strings.builder_make(context.temp_allocator)
		for c in transmute([]byte)text do if c != ' ' && c != '\n' && c != '\t' && c != '(' && c != ')' do strings.write_byte(&b, c)
		return strings.to_string(b)
	}
	return without(a) == without(b)
}

// One that is put together here has no words of its own.
text_of_new_node :: proc(node: ^Ast_Node, in_real := false) -> string {
	if .Real in node.traversal_flags && !in_real && len(node.children) > 0 do return fmt.tprintf("#Real(%s)", text_of_new_node(node, true))
	parts := make([]string, len(node.children))
	for &part, i in parts {
		child := node.children[i]
		part = text_of_new_node(child, in_real)
		if node.id != .None && child.id != .None && operators[child.id].precedence < operators[node.id].precedence + int(i == 1) do part = fmt.tprintf("(%s)", part)
	}
	switch {
	case node.type == .None: return ""
	case node.type == .Ident || node.type == .Int || node.type == .String || node.type == .Rune: return node.text
	case node.type == .Member: return fmt.tprintf(".%s", node.text)
	case node.type == .Part: return fmt.tprintf("%s[%s:%s]", parts[0], parts[1], parts[2])
	case node.type == .Index: return fmt.tprintf("%s[%s]", parts[0], parts[1])
	case node.type == .Literal: return fmt.tprintf("{%s}", strings.join(parts, ", "))
	case node.type == .Rest: return fmt.tprintf("..%s", parts[0])
	case node.type == .List: return strings.join(parts, ", ", context.temp_allocator)
	case node.type == .Field: return fmt.tprintf("%s.%s", parts[0], node.text)
	case node.type == .Behind: return fmt.tprintf("%s^", parts[0])
	case node.type == .Func && strings.has_suffix(node.text, "#" + VISITS): return fmt.tprintf("%s(%s(%s), %s)", VISITS, node.text[:len(node.text)-len(VISITS)-1], strings.join(parts[:len(parts)-1], ", "), parts[len(parts)-1])
	case node.type == .Forall || node.type == .Exists: return text_of_quantifier(node, in_real)
	case node.type == .Function:
		for var, i in variables_of(node) do parts[i] = fmt.tprintf("%s: %s", var.text, text_of_type_name(var.type_name))
		return fmt.tprintf("func(%s) -> %s {{ %s }}", strings.join(parts[:len(parts)-1], ", "), text_of_type_name(node.type_name), parts[len(parts)-1])
	case node.type == .If && len(parts) == 3: return fmt.tprintf("(%s if %s else %s)", parts[1], parts[0], parts[2])
	case node.id != .None && len(parts) == 1: return fmt.tprintf("%s%s", operators[node.id].text, parts[0])
	case node.type == .Func && node.text == CALLED: return fmt.tprintf("%s(%s)", parts[0], strings.join(parts[1:], ", "))
	case node.type == .Func && node.id == .None: return fmt.tprintf("%s(%s)", node.text, strings.join(parts, ", "))
	case node.id != .None && len(parts) == 2: return fmt.tprintf("%s %s %s", parts[0], operators[node.id].text, parts[1])
	}
	words := words_of_node(node, verifier.file.src)
	return words if words != "" else node.text
}

// The parser has written a range down twice, for the variable and as a condition, see parse_forall().
text_of_quantifier :: proc(node: ^Ast_Node, in_real := false) -> string {
	b := strings.builder_make(context.temp_allocator)
	strings.write_string(&b, "forall " if node.type == .Forall else "exists ")
	body := last(node)
	conditions := conjuncts_of_node(first(body) if node.type == .Forall && body.id == .Implies else body)
	ranges := 0
	for var, i in variables_of(node) {
		if i > 0 do strings.write_string(&b, ", ")
		if var.type_name.name == IN_RANGE && len(var.children) == 2 {
			low, high, op := text_of_new_node(first(var)), text_of_new_node(last(var)), "=" if .Inclusive in var.traversal_flags else "<"
			is_said := len(conditions) >= ranges + 2 && (node.type == .Exists || body.id == .Implies)
			is_said &&= text_of_new_node(conditions[ranges]) == fmt.tprintf("%s <= %s", low, var.text)
			is_said &&= text_of_new_node(conditions[ranges + 1]) == fmt.tprintf("%s <%s %s", var.text, "=" if op == "=" else "", high)
			if is_said do ranges += 2
			fmt.sbprintf(&b, "%s in %s..%s%s" if is_said else "%s: int", ..([]any{var.text, low, op, high})[:4 if is_said else 1])
		} else {
			strings.write_string(&b, var.text)
			if len(var.children) > 0 do fmt.sbprintf(&b, ": %s", text_of_node(first(var)))
			else if var.type_name.name != "" do fmt.sbprintf(&b, ": %s", text_of_type_name(var.type_name))
		}
	}
	strings.write_string(&b, " :: ")
	if ranges > 0 {
		conditions = conditions[ranges:]
		for condition, i in conditions do fmt.sbprintf(&b, "%s%s", " && " if i > 0 else "", text_of_new_node(condition, in_real))
		if node.type == .Exists do return strings.to_string(b)
		if len(conditions) > 0 do strings.write_string(&b, " ==> ")
		body = last(body)
	}
	strings.write_string(&b, text_of_new_node(body, in_real))
	return strings.to_string(b)
}
