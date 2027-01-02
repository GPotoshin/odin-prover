package main

import "core:fmt"
import "core:odin/ast"
import "core:odin/parser"
import "core:odin/tokenizer"
import "core:os"
import "core:path/filepath"
import "core:slice"
import "core:strings"

/*
In the text of a package there are also the ones that it imports, and everything is found by its name. So the names of the others get
the one of their package in front of them, like order.is_sorted, in its own file and in all that import it. A name that several
files of a package declare gets the name of its file after it, like main@search. Only preds aren't, because they can be
overloaded, see find_meanings().
*/

find_names :: proc(definitions: ^Definitions) {
	Name :: struct {
		name: string,
		source: ^Source_File,
		is_private, is_only_here, is_pred, is_variable, is_group: bool,
	}
	names: [dynamic]Name
	for value_decl in value_decls() {
		source := source_of(value_decl.pos.line)
		// Types written in a .1prover file have no Odin file tags.
		who := visibility(source.file.tree, value_decl) if source.file != nil else parser.Private_Flag.Public
		for name, i in value_decl.names do if plain_name(name) != "_" {
			is_group := false
			if i < len(value_decl.values) do _, is_group = value_decl.values[i].derived_expr.(^ast.Proc_Group)
			append(&names, Name{plain_name(name), source, who != .Public, who == .File, false, can_be_changed(value_decl), is_group})
		}
	}
	for named in all_named(definitions) do append(&names, Name{name = named.name, source = source_of(named.line), is_pred = named.kind == .Pred})
	pkg := verifier.sources[len(verifier.sources)-1].owner
	is_in_another_file :: proc(name: Name, all: []Name) -> bool {
		for other in all do if other.name == name.name && other.source != name.source && other.source.owner == name.source.owner {
			if !other.is_pred && (name.is_only_here || !other.is_only_here) do return true
		}
		return false
	}
	in_text := make([]string, len(names))
	for name, i in names {
		// In core:math, keep Odin's exp, sqrt, etc. qualified even when
		// checking the package itself. rename_node leaves the corresponding
		// exact functions in clauses unqualified, as for an imported package.
		qualify := name.source.owner != pkg || (name.is_group && pkg != nil && pkg.is_collection && is_exact_function(name.name))
		in_text[i] = fmt.aprintf("%s%s", name.source.owner.prefix, name.name) if qualify else name.name
		if !name.is_pred && is_in_another_file(name, names[:]) do in_text[i] = fmt.aprintf("%s@%s", in_text[i], filepath.stem(name.source.path))
		if name.is_variable do in_text[i] = fmt.aprintf("%s%s", in_text[i], PACKAGE_VARIABLE)
	}
	for name, i in names {
		is_only_here := name.is_only_here || strings.contains(in_text[i], "@")
		for &source in verifier.sources {
			if source.owner == name.source.owner && (!is_only_here || &source == name.source) do if in_text[i] != name.name do source.names[name.name] = in_text[i]
			if !name.is_private && !is_only_here do for other in source.imports do if other.owner == name.source.owner && other.owner != nil {
				source.names[fmt.aprintf("%s.%s", other.name, name.name)] = in_text[i]
			}
		}
	}
	use_first_names()
}

// size :: length, and length is a procedure of this package: whoever says size means length.
use_first_names :: proc() {
	for changed := true; changed; {
		changed = false
		for value_decl in value_decls() {
			if value_decl.is_mutable || len(value_decl.names) != 1 || len(value_decl.values) != 1 || value_decl.type != nil do continue
			name, first := plain_name(value_decl.names[0]), plain_name(value_decl.values[0])
			if name == "" || first == "" || name == first do continue
			text_of :: proc(source: ^Source_File, name: string) -> string { text, is_known := source.names[name]; return text if is_known else name }
			own := source_of(value_decl.pos.line)
			first_text, second_text, is_one := text_of(own, first), text_of(own, name), false
			for other in value_decls() do if source := source_of(other.pos.line); source.owner == own.owner && len(other.values) == len(other.names) do for declared, i in other.names {
				_, is_proc := other.values[i].derived_expr.(^ast.Proc_Lit)
				is_one ||= is_proc && text_of(source, plain_name(declared)) == first_text
			}
			if !is_one do continue
			for &source in verifier.sources {
				for _, &text in source.names do if text == second_text do text = first_text
				if source.owner == own.owner && name not_in source.names do source.names[name] = first_text
			}
			for declaration, i in verifier.file.decls do if declaration.derived_stmt == value_decl.derived_stmt {
				ordered_remove(&verifier.file.decls, i)
				break
			}
			changed = true
			break
		}
	}
}

name_in_file :: proc(name: string) -> string { return without_file(name[strings.last_index_byte(name, '.')+1:]) }

without_file :: proc(name: string) -> string { at := strings.index_byte(name, '@'); return name if at < 0 else name[:at] }

// The pred with this name, or the ones of the group with this name that take as many parameters, see evaluate_overloaded(). What is defined in a file
// hides the same name from another file, and anything hides the same from built_in.1prover. A constant is a pred without parameters.
find_meanings :: proc(node: ^Ast_Node) {
	here := source_of(node.line)
	if len(verifier.preds) == 0 do return
	meanings: [dynamic]^Pred
	for pred in all_with_name(node.text, here) do if len(pred.params) - len(pred.lengths) - len(pred.columns) == len(node.children) && (node.type == .Func || pred.is_constant) do append(&meanings, pred)
	if node.type == .Ident && len(meanings) > 0 do node.type = .Func
	if node.type == .Ident do for pred in all_with_name(node.text, here) do append(&meanings, pred) // twice(shift, x), if it is no variable
	node.meanings = meanings[:]
	if len(meanings) > 0 || node.type != .Func do return
	// at_least(a, 3) with a 'from: int = 0' behind it
	for pred in all_with_name(node.text, here) {
		count := len(pred.params) - len(pred.lengths) - len(pred.columns)
		if len(node.children) < count && len(node.children) in pred.defaults do append(&meanings, pred)
	}
	if len(meanings) != 1 do return
	pred := meanings[0]
	for i in len(node.children)..<len(pred.params) - len(pred.lengths) - len(pred.columns) {
		value, locals := copy_of_tree(pred.defaults[i]), Local_Names{}
		rename_node(value, source_of(pred.place.line), &locals)
		append(&node.children, value)
	}
	node.meanings = slice.clone(meanings[:])
}

all_with_name :: proc(name: string, here: ^Source_File, depth := 0) -> []^Pred {
	found := make([dynamic]^Pred, context.temp_allocator)
	best := 0
	for list, is_group in ([2][]^Pred{verifier.preds[:], verifier.groups[:]}) do for pred in list do if pred.name == name && pred.original == nil {
		nearness := 1 if pred.is_built_in else 2 if source_of(pred.place.line) != here else 3
		if nearness == 1 && find_declaration(name) != nil || nearness < best do continue
		if nearness > best do clear(&found)
		best = nearness
		if is_group == 0 do append(&found, pred)
		else if depth < 10 do for member in pred.body.children do for one in all_with_name(member.text, source_of(pred.place.line), depth + 1) do add_once(&found, one)
	}
	return found[:]
}

Local_Names :: map[string]bool

// How the text calls what a file calls by this name. The constants and types of a library are only declared there once somebody needs them.
name_in_text :: proc(source: ^Source_File, name: string) -> (in_text: string, is_known: bool) {
	if source == nil do return
	if in_text, is_known = source.names[name]; is_known do return
	at := strings.index_byte(name, '.')
	if at < 0 && source.library != "" do return from_library(Import{path = source.library}, name)
	for other in source.imports do if at > 0 && other.name == name[:at] && strings.contains(other.path, ":") && !strings.contains(name[at+1:], ".") do return from_library(other, name[at+1:])
	return
}

libraries: map[string]string // the paths of the ones that names were taken from, by the prefix, because two can have the same name

// RUNE_SELF of core:unicode/utf8 is the declaration utf8.RUNE_SELF here, and what it is made of is declared as well. What a procedure of a
// library does is only known from its clauses, so these are left out.
from_library :: proc(library: Import, name: string) -> (in_text: string, is_known: bool) {
	folder, _ := strings.replace(library.path, ":", "/", 1, context.temp_allocator)
	owner := library.owner if library.owner != nil else known_packages[fmt.tprintf("%s%s", collections_root, folder)]
	prefix := owner.prefix if owner != nil else fmt.tprintf("%s.", name_of_import(library.path))
	is_taken := prefix in libraries && libraries[prefix] != library.path
	if owner == nil do for _, other in known_packages do is_taken ||= other.prefix == prefix
	if is_taken do prefix = fmt.tprintf("%s~%s.", name_of_import(library.path), hash_of(library.path)[:4])
	in_text = fmt.aprintf("%s%s", prefix, name)
	if find_declaration(in_text) != nil do return in_text, true
	file, declaration := find_in_library(library.path, name)
	if declaration == nil do return
	if prefix not_in libraries {
		context.allocator = permanent_allocator
		libraries[strings.clone(prefix)] = strings.clone(library.path)
	}
	line := tokenizer.Pos{file = verifier.file.fullpath, line = verifier.sources[len(verifier.sources)-1].first_line}
	tree := read_made_code(file.tree.src[declaration.pos.offset:declaration.end.offset], line, line) or_return
	made := tree.decls[0].derived_stmt.(^ast.Value_Decl) or_return
	for one in made.names do one.derived_expr.(^ast.Ident).name = fmt.aprintf("%s%s", prefix, plain_name(one))
	append(&verifier.file.decls, made)
	source := new_clone(Source_File{file = file, library = library.path, imports = file.imports[:]})
	for value in made.values do rename_in(value, source)
	rename_in(made.type, source)
	return in_text, true
}

// Only a file that has a line like this is parsed: most libraries are large, and only a few names of them are needed.
find_in_library :: proc(path, name: string) -> (found: ^Odin_File, declaration: ^ast.Value_Decl) {
	@(static) parsed: map[string]^Odin_File
	@(static) declaring: map[string]map[string][dynamic]string // the files of each library that have a line like this, by the name
	context.allocator = permanent_allocator
	if path not_in declaring do declaring[strings.clone(path)] = files_by_name(path)
	files := declaring[path]
	for file_path in files[name] {
		if file_path not_in parsed do parsed[file_path] = read_odin_file(file_path)
		file := parsed[file_path]
		if file.tree == nil do return nil, nil
		if !is_for_this_system(file.tree, file_path[strings.last_index_byte(file_path, '/') + 1:]) do continue
		for stmt in file.tree.decls {
			d := stmt.derived_stmt.(^ast.Value_Decl) or_continue
			for one in d.names do if plain_name(one) == name {
				if declaration != nil || d.is_mutable || len(d.values) != len(d.names) || slice.any_of_proc(d.values, is_procedure) do return nil, nil
				found, declaration = file, d
			}
		}
	}
	return
}

files_by_name :: proc(path: string) -> (files: map[string][dynamic]string) {
	collection, _, rest := strings.partition(path, ":")
	folder := fmt.tprintf("%s/%s/%s", strings.trim_right(ODIN_ROOT, "/"), collection, rest)
	infos, error := os.read_all_directory_by_path(folder, context.temp_allocator)
	if error != nil do return
	for info in infos do if strings.has_suffix(info.name, ".odin") && !strings.has_suffix(info.name, "_test.odin") {
		file_path := strings.clone(path_in(folder, info.name))
		content := os.read_entire_file(file_path, context.temp_allocator) or_continue
		rest := string(content)
		for line in strings.split_lines_iterator(&rest) {
			end := 0
			for end < len(line) && is_part_of_name(line[end]) do end += 1
			if end == 0 || !strings.contains_rune(line[end:], ':') do continue
			name := line[:end]
			if name not_in files do files[strings.clone(name)] = make([dynamic]string)
			if all := &files[name]; !slice.contains(all[:], file_path) do append(all, file_path)
		}
	}
	return
}

// All names in some code become the ones of the text.
rename_in :: proc(code: ^ast.Node, source: ^Source_File) {
	Renaming :: struct {
		source: ^Source_File,
		locals: Local_Names,
		code: ^ast.Node,
	}
	rename :: proc(visitor: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
		if node == nil do return nil
		using renaming := cast(^Renaming)visitor.data
		#partial switch n in node.derived {
		case ^ast.Ident:
			if n.name not_in locals do rename_name(&n.name, source)
			else if new_name, known := name_in_text(source, n.name); known && is_package_variable(new_name) && !is_local_at(code, n) do n.name = new_name
		case ^ast.Selector_Expr:
			if before := plain_name(n.expr); before != "" && before not_in locals {
				if new_name, known := name_in_text(source, fmt.tprintf("%s.%s", before, n.field.name)); known {
					ident := identifier(n, new_name).derived_expr.(^ast.Ident)
					n.derived, n.derived_expr = ident, ident
					return nil
				}
				for other in source.imports do if other.name == before && other.owner != nil do missing_name(other, n.field.name, n.pos.line)
			}
			ast.walk(visitor, n.expr)
			return nil
		case ^ast.Call_Expr:
			if ident, is_ident := n.expr.derived_expr.(^ast.Ident); is_ident do if new_name, known := name_in_text(source, ident.name); known && !locals[ident.name] {
				if value := find_declaration(new_name); value == nil || ident.name not_in locals || is_procedure(value) do ident.name = new_name
			}
		case ^ast.Field:
			ast.walk(visitor, n.type)
			ast.walk(visitor, n.default_value)
			return nil
		case ^ast.Field_Value:
			ast.walk(visitor, n.value)
			return nil
		case ^ast.Enum_Type:
			ast.walk(visitor, n.base_type)
			return nil
		case ^ast.Implicit_Selector_Expr, ^ast.Branch_Stmt, ^ast.Attribute: return nil
		}
		return visitor
	}
	if code == nil do return
	renaming := Renaming{source, local_names(code), code}
	// A member name is not a local in the field types. For example,
	// time in "time: time.Duration" still denotes the imported package.
	if structure, ok := code.derived.(^ast.Struct_Type); ok && structure.poly_params == nil && structure.fields != nil {
		for member in structure.fields.list do for field in member.names do delete_key(&renaming.locals, plain_name(field))
	}
	ast.walk(&ast.Visitor{data = &renaming, visit = rename}, code)
}

rename_code :: proc() {
	for value_decl in value_decls() do for name in value_decl.names {
		if ident, is_ident := name.derived_expr.(^ast.Ident); is_ident do rename_name(&ident.name, source_of(value_decl.pos.line))
	}
	verifier.declared = {}
	for value_decl in value_decls() {
		source := source_of(value_decl.pos.line)
		for value in value_decl.values do rename_in(value, source)
		rename_in(value_decl.type, source)
	}
}

is_procedure :: proc(value: ^ast.Expr) -> bool {
	#partial switch _ in value.derived_expr {
	case ^ast.Proc_Lit, ^ast.Proc_Group: return true
	}
	return false
}

local_names :: proc(value: ^ast.Node) -> (locals: Local_Names) {
	add :: proc(locals: ^Local_Names, names: ..^ast.Expr) {
		for name in names do if name != nil && plain_name(name) not_in locals do locals[plain_name(name)] = false
	}
	for node in nodes_in(value) do #partial switch n in node.derived {
	case ^ast.Field:
		add(&locals, ..n.names)
		if n.type != nil do #partial switch _ in n.type.derived_expr {
		case ^ast.Proc_Type, ^ast.Poly_Type: for name in n.names do locals[plain_name(name)] = true
		}
	case ^ast.Value_Decl: add(&locals, ..n.names)
	case ^ast.Range_Stmt:
		add(&locals, ..n.vals)
		add(&locals, n.label)
	case ^ast.For_Stmt:          add(&locals, n.label)
	case ^ast.Unroll_Range_Stmt: add(&locals, n.val0, n.val1)
	case ^ast.Type_Switch_Stmt: if tag, is_assignment := n.tag.derived_stmt.(^ast.Assign_Stmt); is_assignment do add(&locals, ..tag.lhs)
	}
	delete_key(&locals, "")
	return
}

missing_name :: proc(from: Import, name: string, line: int) {
	if from.owner.is_collection do return
	for declaration in verifier.file.decls do if source_of(declaration.pos.line).owner == from.owner {
		if _, is_value_decl := declaration.derived_stmt.(^ast.Value_Decl); !is_value_decl && name in local_names(declaration) do return
	}
	verifier.has_missing_names = true
	for value_decl in value_decls() do if source_of(value_decl.pos.line).owner == from.owner {
		for other in value_decl.names do if name_in_file(plain_name(other)) == name {
			tell(.Not_Verified, line, "", "'%s' is private in the package %s", name, from.owner.path)
			return
		}
	}
	tell(.Not_Verified, line, "", "there is no '%s' in the package %s", name, from.owner.path)
}

rename_name :: proc(name: ^string, source: ^Source_File) {
	if new_name, known := name_in_text(source, name^); known do name^ = new_name
}

rename_node :: proc(node: ^Ast_Node, source: ^Source_File, locals: ^Local_Names) {
	if node == nil || .Renamed in node.traversal_flags do return
	node.traversal_flags += {.Renamed}
	#partial switch node.type {
	case .Func, .Ident: if node.id == .None && (!locals[node.text] if node.type == .Func else node.text not_in locals) {
		before := node.text
		node.traversal_flags += {.Global}
		rename_name(&node.text, source)
		find_meanings(node)
		if node.type == .Func && len(node.meanings) == 0 do write_out(node)
		if node.type == .Func && before == VISITS && len(node.meanings) == 0 && len(node.children) == 2 && is_call(first(node)) {
			for child in node.children do rename_node(child, source, locals)
			what := first(node)
			if len(what.meanings) == 1 do if visits := visits_of(what.meanings[0]); visits != nil {
				inject_at(&what.children, len(what.children), last(node))
				node.text, node.children = visits.name, what.children
				node.meanings = slice.clone([]^Pred{visits})
			}
			return
		}
		if node.type == .Func && len(node.children) == 1 && is_exact_function(before) && before != node.text {
			if value := find_declaration(node.text); value != nil do if _, is_group := value.derived_expr.(^ast.Proc_Group); is_group do node.text = before
		}
		if node.type == .Func && len(node.meanings) == 0 && find_declaration(node.text) != nil do if name := built_in_behind(node.text); name != "" && find_declaration(name) == nil do node.text = name
		at := strings.index_byte(before, '.')
		if at > 0 && before == node.text && source != nil && before not_in source.names do for other in source.imports do if other.name == before[:at] && other.owner != nil do missing_name(other, before[at+1:], node.line)
	}
	case .Var, .Convert, .Variant:
		rename_type(&node.type_name, source)
		make_list(&node.type_name, true)
	case .Forall, .Exists, .Function, .Let:
		if node.type == .Function do rename_type(&node.type_name, source)
		inside: Local_Names
		for name, can_be_called in locals do inside[name] = can_be_called
		if node.type == .Let do inside[node.text] = false
		else do for var in variables_of(node) do inside[var.text] = false
		if node.type == .Let do for child in node.children do rename_node(child, source, &inside)
		else {
			rename_node(last(node), source, &inside)
			for var in variables_of(node) do if var.type_name.is_slice && is_given_to_slice(last(node), var.text) do rename_type(&var.type_name, source)
			else do rename_node(var, source, &inside)
		}
		return
	}
	for child in node.children do rename_node(child, source, locals)
}

// sum_of(a) in 'forall a: []int :: ...', where sum_of is about a slice of the code. Otherwise it's a list, see make_list().
is_given_to_slice :: proc(node: ^Ast_Node, name: string) -> bool {
	for part in nodes_in(node) do if part.type == .Func do for child, i in part.children do if child.type == .Ident && child.text == name {
		for pred in part.meanings do if i < len(pred.types) && pred.types[i].is_slice do return true
	}
	return false
}

// unchanged(x) is x == old(x), and fits(T, x) is x in min(T)..=max(T), if the code has nothing else with this name.
write_out :: proc(node: ^Ast_Node) {
	if node.text != "unchanged" && node.text != "fits" || find_declaration(node.text) != nil do return
	for list in ([2][]^Pred{verifier.lemmas[:], verifier.axioms[:]}) do for own in list do if own.name == node.text do return
	children := node.children
	switch {
	case node.text == "unchanged" && len(children) == 1:
		node.type, node.id, node.text = .Rel, .Eq, operators[.Eq].text
		node.children = {}
		append(&node.children, children[0], make_node(.Func, node.line, "old", copy_of_tree(children[0])))
	case node.text == "fits" && len(children) == 2 && children[0].type == .Ident:
		end :: proc(name: string, type: ^Ast_Node) -> ^Ast_Node { return make_node(.Func, type.line, name, copy_of_tree(type)) }
		whole := join_nodes(.And, join_nodes(.Leq, end("min", children[0]), children[1]), join_nodes(.Leq, copy_of_tree(children[1]), end("max", children[0])))
		node.type, node.id, node.text, node.children = whole.type, whole.id, whole.text, whole.children
	}
}

rename_type :: proc(type: ^Type_Name, source: ^Source_File) {
	if type.key != nil do rename_type(type.key, source)
	if type.inside != nil do rename_type(type.inside, source)
	else if !type.is_polymorphic && !type.is_procedure do rename_name(&type.name, source)
	if type.specialization != nil do rename_type(type.specialization, source)
	for &argument in type.arguments do rename_type(&argument, source)
}

rename_clause :: proc(clause: ^Clause, locals: ^Local_Names) {
	source := source_of(clause.line)
	rename_node(clause.prop, source, locals)
	if clause.type == .Ghost && !clause.is_new do rename_name(&clause.target, source)
}

rename_inside :: proc(pred: ^Pred) {
	source := source_of(pred.place.line)
	locals: Local_Names
	for param in pred.params do locals[param] = true
	rename_node(pred.body, source, &locals)
	rename_node(pred.decreases, source, &locals)
	rename_node(pred.requires, source, &locals)
	for &clause in pred.hints do rename_clause(&clause, &locals)
}

rename_definitions :: proc(definitions: ^Definitions) {
	all := ([3][]^Pred{definitions.preds[:], definitions.axioms[:], definitions.lemmas[:]})
	for list in all do for pred in list {
		source := source_of(pred.place.line)
		rename_name(&pred.name, source)
		pred.place.text = pred.name
		for &type in pred.types {
			rename_type(&type, source)
			make_list(&type)
		}
		rename_type(&pred.result, source)
		make_list(&pred.result, true)
	}
	for group in definitions.groups {
		source := source_of(group.place.line)
		rename_name(&group.name, source)
		for member in group.body.children do rename_name(&member.text, source)
	}
	for list in all do for pred in list do rename_inside(pred)
	for &type in definitions.types {
		source := source_of(type.place.line)
		rename_name(&type.name, source)
		rename_type(&type.alias, source)
		make_list(&type.alias, true)
	}
	for &ghost in definitions.ghosts {
		source := source_of(ghost.place.line)
		rename_name(&ghost.name, source)
		rename_type(&ghost.type, source)
		make_list(&ghost.type, true)
	}
	for &invariant in definitions.type_invariants {
		if len(invariant.clauses) == 0 do continue
		rename_name(&invariant.name, source_of(invariant.clauses[0].line))
		locals: Local_Names
		if value := find_declaration(invariant.name); value != nil do locals = local_names(value)
		locals["it"] = false
		for &clause in invariant.clauses do rename_clause(&clause, &locals)
	}
}

rename_theorem :: proc(theorem: ^Theorem) {
	source := source_of(theorem.line)
	theorem.key = theorem.name
	rename_name(&theorem.key, source)
	theorem.name = without_file(theorem.key)
	locals := local_names(theorem.lit)
	for ghost in theorem.ghosts do for clause in ghost.clauses {
		if clause.type == .Label || clause.type == .Ghost && clause.is_new do locals[clause.target] = false
	}
	if theorem.lit != nil do for label in labels_in(theorem.lit.body) do locals[label.name] = false
	// What the body declares isn't there outside of it.
	outside := local_names(theorem.lit.type)
	for name, can_be_called in locals do if new_name, known := name_in_text(source, name); !known || !is_package_variable(new_name) do outside[name] = can_be_called
	for &clause in theorem.spec.clauses do rename_clause(&clause, &outside)
	for _, &spec in theorem.loops do for &clause in spec.clauses do rename_clause(&clause, &locals)
	for ghost in theorem.ghosts do for &clause in ghost.clauses do rename_clause(&clause, &locals)
}

// 'when MODE == .Small { LIMIT :: 10 }' outside of all procedures: what is in the branch that is taken is declared like everything else.
// All names are still the ones from the files, and two of them can have the same one. So each file only sees what is there for it.
choose_declarations :: proc() {
	sources: [dynamic]^Source_File
	for declaration in verifier.file.decls do if _, is_when := declaration.derived_stmt.(^ast.When_Stmt); is_when do add_once(&sources, source_of(declaration.pos.line))
	all := verifier.file.decls
	for source in sources {
		verifier.file.decls, verifier.records, verifier.enumerations, verifier.literals = {}, {}, {}, {}
		for declaration in all do if source_of(declaration.pos.line) == source do append(&verifier.file.decls, declaration)
		for declaration in all do if other := source_of(declaration.pos.line); other != source && other.owner == source.owner {
			value_decl := declaration.derived_stmt.(^ast.Value_Decl) or_continue
			if visibility(other.file.tree, value_decl) != .File do append(&verifier.file.decls, declaration)
		}
		for again := true; again; {
			again = false
			for i := 0; i < len(verifier.file.decls); i += 1 {
				verifier.declared.count = -1
				choice := verifier.file.decls[i].derived_stmt.(^ast.When_Stmt) or_continue
				condition := constant(choice.cond)
				if condition.type == nil || condition.kind != .Bool do continue
				value := simplified(condition.ast)
				if value != true_formula && value != false_formula do continue // it depends on the build
				verifier.file.decls[i], again = ast.new(ast.Empty_Stmt, choice.pos, choice.end), true
				chosen := choice.body if value == true_formula else choice.else_stmt
				if chosen == nil do continue
				if block, is_block := chosen.derived_stmt.(^ast.Block_Stmt); is_block {
					append(&verifier.file.decls, ..block.stmts)
					append(&all, ..block.stmts)
				} else do append(&verifier.file.decls, chosen)
			}
		}
		start_z3() // the types will be read again, and Z3 takes a name only once
	}
	verifier.file.decls, verifier.declared.count = all, -1
	if len(sources) > 0 do verifier.records, verifier.enumerations, verifier.literals = {}, {}, {}
}

// A procedure, type or constant inside of a procedure becomes a declaration of the package: 'sum' inside of solve() is 'sum@solve'. A
// procedure without a name, like in sort_by(a, proc(x, y: int) -> bool { ... }), gets one.
move_out_declarations :: proc() {
	Search :: struct {
		outer: string,
		lit: ^ast.Proc_Lit, // of the outer one
		names: map[string]bool,
	}
	search: Search
	visitor := ast.Visitor{data = &search, visit = proc(visitor: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
		if node == nil do return nil
		search := cast(^Search)visitor.data
		#partial switch n in node.derived {
		case ^ast.Block_Stmt: n.stmts = without_constants(search, n, n.stmts)
		case ^ast.Case_Clause: n.body = without_constants(search, n, n.body)
		case ^ast.Proc_Lit: if n.body != nil {
			lit := new_clone(n^)
			lit.derived, lit.derived_expr = lit, lit
			name := identifier(n, fmt.aprintf("procedure_%d_%d", line_in_file(n.pos.line), n.pos.column))
			declaration := ast.new(ast.Value_Decl, n.pos, n.end)
			declaration.names, declaration.values = slice.clone([]^ast.Expr{name}), slice.clone([]^ast.Expr{lit})
			append(&verifier.file.decls, declaration)
			n.derived, n.derived_expr = name.derived, name.derived_expr
		}
		}
		return visitor
	}}
	without_constants :: proc(search: ^Search, block: ^ast.Node, statements: []^ast.Stmt) -> []^ast.Stmt {
		kept: [dynamic]^ast.Stmt
		for statement in statements {
			value_decl, is_value_decl := statement.derived_stmt.(^ast.Value_Decl)
			if is_value_decl && !value_decl.is_mutable && can_move(search, block, value_decl) {
				if value_decl.docs != nil && is_statement(value_decl.docs) do value_decl.docs = nil
				for value, i in value_decl.values do if lit, is_proc := value.derived_expr.(^ast.Proc_Lit); is_proc do hand_on_types(search.lit, lit, block, plain_name(value_decl.names[i]))
				append(&verifier.file.decls, statement)
			}
			else do append(&kept, with_known_elements(statement))
		}
		return kept[:]
	}
	is_statement :: proc(comment: ^ast.Comment_Group) -> bool {
		for line in comment.list do for word in strings.fields(line.text, context.temp_allocator) do switch word {
		case "//", "/*", "@Verif", "@Real":
		case: return word == "ghost" || word == "assert" || word == "use" || word == "label"
		}
		return false
	}
	can_move :: proc(search: ^Search, block: ^ast.Node, value_decl: ^ast.Value_Decl) -> bool {
		for name in value_decl.names {
			new_name := fmt.tprintf("%s@%s", plain_name(name), search.outer)
			if search.names[new_name] || count_declarations(block, plain_name(name)) != 1 do return false
		}
		for name in value_decl.names {
			new_name := fmt.aprintf("%s@%s", plain_name(name), search.outer)
			search.names[new_name] = true
			rename_uses(block, plain_name(name), new_name)
		}
		return true
	}
	for i := 0; i < len(verifier.file.decls); i += 1 {
		value_decl := verifier.file.decls[i].derived_stmt.(^ast.Value_Decl) or_continue
		for value, j in value_decl.values do if lit, is_proc := value.derived_expr.(^ast.Proc_Lit); is_proc && lit.body != nil {
			search.outer, search.lit = plain_name(value_decl.names[j]), lit
			ast.walk(&visitor, lit.body)
		}
	}
}

// A procedure inside of a generic one can use its T. So it gets a '$T: typeid' of its own, and each call hands it on.
hand_on_types :: proc(outer, inner: ^ast.Proc_Lit, block: ^ast.Node, name: string) {
	if outer.type.params == nil do return
	given: [dynamic]string
	fields: [dynamic]^ast.Field
	for field in outer.type.params.list do for poly in find_all(field, ^ast.Poly_Type) {
		type := poly.type.name
		if slice.contains(given[:], type) || count_declarations(inner, type) > 0 do continue
		is_used := false
		for used in find_all(inner, ^ast.Ident) do is_used ||= used.name == type
		if !is_used do continue
		own := ast.new(ast.Poly_Type, inner.pos, inner.end)
		own.type = identifier(inner, type).derived_expr.(^ast.Ident)
		declared := ast.new(ast.Field, inner.pos, inner.end)
		declared.names, declared.type = slice.clone([]^ast.Expr{own}), ast.new(ast.Typeid_Type, inner.pos, inner.end)
		for other in field.names do if other.derived == poly.derived do declared.type = field.type
		append(&given, type)
		append(&fields, declared)
	}
	if len(given) == 0 do return
	if inner.type.params == nil do inner.type.params = ast.new(ast.Field_List, inner.pos, inner.end)
	inner.type.params.list = slice.concatenate([][]^ast.Field{fields[:], inner.type.params.list})
	inner.type.generic = true
	for call in find_all(block, ^ast.Call_Expr) do if plain_name(call.expr) == name {
		types := make([]^ast.Expr, len(given))
		for &type, i in types do type = identifier(call, given[i])
		call.args = slice.concatenate([][]^ast.Expr{types, call.args})
	}
}

with_known_elements :: proc(statement: ^ast.Stmt) -> ^ast.Stmt {
	if unrolled, is_unrolled := statement.derived_stmt.(^ast.Unroll_Range_Stmt); is_unrolled { // it does the same as any other loop
		loop := ast.new(ast.Range_Stmt, statement.pos, statement.end)
		loop.label, loop.expr, loop.body = unrolled.label, unrolled.expr, unrolled.body
		loop.vals = slice.clone([]^ast.Expr{unrolled.val0, unrolled.val1}[:2 if unrolled.val1 != nil else 1 if unrolled.val0 != nil else 0])
		return with_known_elements(loop)
	}
	loop, is_range := statement.derived_stmt.(^ast.Range_Stmt)
	if !is_range do return statement
	name_elements(loop)
	return count_through(loop)
}

// In for &x, i in a { ... } x is only another name for a[i]. So is row in for row in rows { row[0] = 1 }.
name_elements :: proc(loop: ^ast.Range_Stmt) {
	if len(loop.vals) == 0 do return
	reference := loop.vals[0]
	if address, is_address := reference.derived_expr.(^ast.Unary_Expr); is_address && address.op.kind == .And do reference = address.expr
	else if !writes_to_elements_of(loop.body, plain_name(reference)) do return
	name, index := plain_name(reference), plain_name(loop.vals[1]) if len(loop.vals) > 1 else "_"
	if name == "" || index == "" do return
	if index == "_" do index = fmt.aprintf("index_of_%s", name)
	// The elements can be rows[y] or s.items too, if the loop doesn't change which ones these are.
	is_plain := plain_name(loop.expr) != ""
	for part in nodes_in(loop.expr) do #partial switch _ in part.derived {
	case ^ast.Ident, ^ast.Index_Expr, ^ast.Basic_Lit:
	case: return
	}
	in_elements := find_all(loop.expr, ^ast.Ident)
	for used in ([]string{name, index}) do if count_declarations(loop.body, used) > 0 do return
	for used in in_elements do if count_declarations(loop.body, used.name) > 0 do return
	for assignment in find_all(loop.body, ^ast.Assign_Stmt) do for changed in assignment.lhs {
		if plain_name(changed) == index do return
		for used in in_elements do if plain_name(changed) == used.name || !is_plain && root_name(changed) == used.name do return
	}
	if !is_plain do for call in find_all(loop.body, ^ast.Call_Expr) do for arg in call.args do for used in in_elements do if root_name(arg) == used.name && built_in_called(call) != "len" do return
	new_name := fmt.aprintf("&%s", name)
	rename_uses(loop.body, name, new_name)
	for used in find_all(loop.body, ^ast.Ident) do if used.name == new_name {
		element := ast.new(ast.Index_Expr, used.pos, used.end)
		element.expr, element.index = ast.clone(loop.expr), identifier(used, index)
		used.derived, used.derived_expr = element, element
	}
	loop.vals = slice.clone([]^ast.Expr{identifier(reference, "_"), identifier(reference, index)})
}

writes_to_elements_of :: proc(body: ^ast.Node, name: string) -> bool {
	is_written := false
	for node in nodes_in(body) do #partial switch n in node.derived {
	case ^ast.Assign_Stmt: for target in n.lhs {
		if plain_name(target) == name do return false
		if index, is_index := strip_parens(target).derived_expr.(^ast.Index_Expr); is_index && plain_name(index.expr) == name do is_written = true
	}
	case ^ast.Range_Stmt: for value in n.vals do if address, is_address := value.derived_expr.(^ast.Unary_Expr); is_address && address.op.kind == .And && plain_name(n.expr) == name do is_written = true
	}
	return is_written && name != ""
}

// Code that isn't in any file lies behind the text, and its lines are the ones of what it stands for.
made_code: string
read_made_code :: proc(code: string, pos, end: tokenizer.Pos) -> (made: ^ast.File, ok: bool) {
	code := strings.concatenate({"package p\n", code})
	made = new_clone(ast.File{src = code, fullpath = verifier.file.fullpath})
	p := parser.Parser{flags = {.Optional_Semicolons}}
	if !parser.parse_file(&p, made) || len(made.decls) != 1 do return nil, false
	offset := len(verifier.file.src) + len(made_code)
	made_code = strings.concatenate({made_code, code}, permanent_allocator)
	for node in nodes_in(made.decls[0]) {
		node.pos.offset, node.end.offset = node.pos.offset + offset, node.end.offset + offset
		node.pos.line, node.end.line = pos.line, end.line
	}
	return made, true
}

// #reverse for x, i in a { ... } is for i := len(a) - 1; i >= 0; i -= 1 { x := a[i]; ... }
// for x in a[low:high] { ... } is for i in low..<low + len(a[low:high]) { x := a[i]; ... }
count_through :: proc(loop: ^ast.Range_Stmt) -> ^ast.Stmt {
	range := strip_parens(loop.expr)
	part, is_part := range.derived_expr.(^ast.Slice_Expr)
	if !loop.reverse && !is_part do return loop
	names := [2]string{"_", "_"}
	for value, i in loop.vals do if i < 2 do names[i] = plain_name(value)
	low, high, first := "0", fmt.tprintf("len(%s)", code_of(range)), ""
	index := names[1]
	if numbers, is_range := range.derived_expr.(^ast.Binary_Expr); is_range && (numbers.op.kind == .Range_Half || numbers.op.kind == .Range_Full || numbers.op.kind == .Ellipsis) {
		low, high, index = code_of(numbers.left), fmt.tprintf("(%s)%s", code_of(numbers.right), "" if numbers.op.kind == .Range_Half else " + 1"), names[0]
	} else {
		elements := plain_name(part.expr if is_part else range)
		if elements == "" || names[0] == "" || names[1] == "" do return loop
		if is_part do for used in find_all(range, ^ast.Ident) do for written in find_all(loop.body, ^ast.Assign_Stmt) do for target in written.lhs do if plain_name(target) == used.name do return loop
		start := fmt.tprintf("(%s) + ", code_of(part.low)) if is_part && part.low != nil else ""
		if index == "_" {
			// Nobody knows this one, so it can be the place in the whole slice. That is easier to understand in a message.
			index = fmt.tprintf("index_of_%s", names[0] if names[0] != "_" else elements)
			if start != "" do low, high, start = fmt.tprintf("(%s)", code_of(part.low)), fmt.tprintf("%s%s", start, high), ""
		}
		if names[0] != "_" do first = fmt.tprintf("%s := %s[%s%s]", names[0], elements, start, index)
	}
	header := fmt.tprintf("%s in %s..<%s", index, low, high) if !loop.reverse else fmt.tprintf("%s := %s - 1; %s >= %s; %s -= 1", index, high, index, low, index)
	code := fmt.tprintf("f :: proc() {{ for %s {{\n%s\n} }", header, first)
	made, is_read := read_made_code(code, loop.pos, loop.pos)
	if !is_read do return loop
	new_loop := find_loops(made.decls[0])[0]
	made_body: ^ast.Stmt
	#partial switch s in new_loop.derived_stmt {
	case ^ast.For_Stmt:
		made_body, s.label = s.body, loop.label
		for statement in ([]^ast.Stmt{s.init, s.post}) do statement.pos, statement.end = loop.pos, loop.end
	case ^ast.Range_Stmt: made_body, s.label = s.body, loop.label
	}
	body := made_body.derived_stmt.(^ast.Block_Stmt)
	inner, is_block := loop.body.derived_stmt.(^ast.Block_Stmt)
	for statement in ([]^ast.Stmt{new_loop, body}) do statement.pos, statement.end = loop.pos, loop.end
	body.open, body.close = loop.body.pos, loop.body.end
	for statement in body.stmts do statement.pos, statement.end = loop.body.pos, loop.body.pos
	body.stmts = slice.concatenate([][]^ast.Stmt{body.stmts, inner.stmts if is_block else {loop.body}})
	if is_block do body.pos, body.end, body.open, body.close, body.uses_do = inner.pos, inner.end, inner.open, inner.close, inner.uses_do
	return new_loop
}

identifier :: proc(like: ^ast.Node, name: string) -> ^ast.Expr {
	made := ast.new(ast.Ident, like.pos, like.end)
	made.name = name
	return made
}

count_declarations :: proc(node: ^ast.Node, name: string) -> (count: int) {
	for part in nodes_in(node) {
		names: []^ast.Expr
		#partial switch n in part.derived {
		case ^ast.Value_Decl: names = n.names
		case ^ast.Range_Stmt: names = n.vals
		case ^ast.Field:      names = n.names
		}
		for other in names do if other != nil && plain_name(other) == name do count += 1
	}
	return
}

rename_uses :: proc(node: ^ast.Node, name, new_name: string) {
	names := [2]string{name, new_name}
	walk(node, &names, visit)
	visit :: proc(names: ^[2]string, node: ^ast.Node) -> bool {
		#partial switch n in node.derived {
		case ^ast.Ident: if n.name == names[0] do n.name = names[1]
		case ^ast.Selector_Expr:
			walk(n.expr, names, visit)
			return false
		case ^ast.Field_Value:
			walk(n.value, names, visit)
			return false
		case ^ast.Struct_Type:
			for field in n.fields.list do walk(field.type, names, visit)
			return false
		case ^ast.Enum_Type, ^ast.Implicit_Selector_Expr: return false
		}
		return true
	}
}

is_moved_out :: proc(outer: ^ast.Proc_Lit, comment: ^ast.Comment_Group) -> bool {
	for value_decl in value_decls() {
		if value_decl.pos.offset <= outer.body.pos.offset || value_decl.end.offset > outer.body.end.offset do continue
		if value_decl.docs == comment || comment.pos.offset > value_decl.pos.offset && comment.pos.offset < value_decl.end.offset do return true
	}
	return false
}

// f(x, scale = 2) becomes f(x, 0, 2) if the second parameter has the default 0. So nobody else has to think about that.
complete_calls :: proc() {
	types: map[string]^ast.Proc_Type
	for value_decl in value_decls() {
		if !value_decl.is_mutable do for value, i in value_decl.values do if lit, is_proc := value.derived_expr.(^ast.Proc_Lit); is_proc do types[plain_name(value_decl.names[i])] = lit.type
	}
	walk(verifier.file, &types, proc(types: ^map[string]^ast.Proc_Type, node: ^ast.Node) -> bool {
		call := node.derived.(^ast.Call_Expr) or_else nil
		if call == nil do return true
		if member := only_member_for(call, types^); member != nil do call.expr = identifier(call, plain_name(member))
		if type := types[plain_name(call.expr)]; type != nil && type.params != nil do complete_call(call, type)
		else if slice.contains(CHANGES_THE_LENGTH, plain_name(call.expr)) && type == nil && len(call.args) > 1 { // resize(&a, n, loc = loc): only for a message
			if last, is_named := call.args[len(call.args)-1].derived_expr.(^ast.Field_Value); is_named && plain_name(last.field) == "loc" do call.args = call.args[:len(call.args)-1]
		}
		return true
	})
}


// parse_i64(text), where parse_i64 is a group and only one procedure in it can be called with one argument. If several can then it depends on the
// types, see find_in_group().
only_member_for :: proc(call: ^ast.Call_Expr, types: map[string]^ast.Proc_Type) -> (only: ^ast.Expr) {
	value := find_declaration(plain_name(call.expr)) if plain_name(call.expr) != "" else nil
	if value == nil do return nil
	group, is_group := value.derived_expr.(^ast.Proc_Group)
	if !is_group do return nil
	for member in group.args {
		type := types[plain_name(member)]
		if type == nil || type.params == nil || variadic_part(type) != nil do return nil
		if complete_args(call, type) == nil do continue
		if only != nil do return nil
		only = member
	}
	return
}

variadic_part :: proc(type: ^ast.Proc_Type) -> ^ast.Ellipsis {
	if len(type.params.list) == 0 || type.params.list[len(type.params.list)-1].type == nil do return nil
	return type.params.list[len(type.params.list)-1].type.derived_expr.(^ast.Ellipsis) or_else nil
}

complete_call :: proc(call: ^ast.Call_Expr, type: ^ast.Proc_Type) {
	if rest := variadic_part(type); rest != nil do put_together(call, type, rest)
	if args := complete_args(call, type); args != nil do call.args = args
}

// All arguments in the order of the parameters, or nil if they don't fit
complete_args :: proc(call: ^ast.Call_Expr, type: ^ast.Proc_Type) -> []^ast.Expr {
	names: [dynamic]string
	args: [dynamic]^ast.Expr
	for field in type.params.list do for name in field.names {
		append(&names, plain_name(name))
		left_out: ^ast.Expr
		if field.default_value != nil {
			tag := ast.new(ast.Tag_Expr, call.pos, call.end)
			tag.op.text, tag.expr = DEFAULT if field.type != nil else DEFAULT_WITH_TYPE, field.default_value
			left_out = tag
		}
		append(&args, left_out)
	}
	if len(call.args) > len(args) do return nil
	for arg, i in call.args {
		named, is_named := arg.derived_expr.(^ast.Field_Value)
		position, is_known := i, true
		if is_named do position, is_known = slice.linear_search(names[:], plain_name(named.field))
		if !is_known do return nil
		args[position] = named.value if is_named else arg
	}
	return args[:] if !slice.contains(args[:], nil) else nil
}

// sum(1, 2, 3) is sum([]int{1, 2, 3}), and sum(..a) is sum(a).
put_together :: proc(call: ^ast.Call_Expr, type: ^ast.Proc_Type, rest: ^ast.Ellipsis) {
	before := -1
	for field in type.params.list do before += len(field.names)
	if call.ellipsis.kind == .Ellipsis {
		if len(call.args) == before + 1 do call.ellipsis = {}
		return
	}
	named := 0
	for arg in call.args do if _, is_one := arg.derived_expr.(^ast.Field_Value); is_one do named += 1
	if named > 0 || len(call.args) < before do return
	pos := call.args[before].pos if len(call.args) > before else call.pos
	elements, of := ast.new(ast.Comp_Lit, pos, call.end), ast.new(ast.Array_Type, rest.pos, rest.end)
	of.elem, elements.type, elements.elems = rest.expr, of, call.args[before:]
	call.args = slice.concatenate([][]^ast.Expr{call.args[:before], {elements}})
}

DEFAULT :: "#default"
DEFAULT_WITH_TYPE :: "#default with type"
