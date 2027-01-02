package main

import "core:odin/ast"
import "core:slice"
import "core:strings"

// An axiom of the built-in ones is only there if a 'use' has its name, and then it belongs to what that proof relies on.
has_use :: proc(axiom: ^Pred, definitions: ^Definitions, theorems: []^Theorem) -> bool {
	for list in ([3][]^Pred{definitions.preds[:], definitions.axioms[:], definitions.lemmas[:]}) do for own in list do if without_file(own.name) == axiom.name do return false
	is_named :: proc(clauses: []Clause, name: string) -> bool {
		for clause in clauses do if clause.type == .Use do for node in nodes_in(clause.prop) do if node.type == .Func && node.text == name do return true
		return false
	}
	for lemma in definitions.lemmas do if is_named(lemma.hints[:], axiom.name) do return true
	for theorem in theorems {
		if is_named(theorem.spec.clauses[:], axiom.name) do return true
		for _, loop in theorem.loops do if is_named(loop.clauses[:], axiom.name) do return true
		for ghost in theorem.ghosts do if is_named(ghost.clauses[:], axiom.name) do return true
	}
	return false
}

collect_theorems :: proc(pkg: ^Package) -> bool {
	all_procs, procs: [dynamic]^Theorem
	others: [dynamic]^Theorem
	definitions: Definitions
	is_broken := false
	choose_declarations()
	move_out_declarations()
	for other in pkg.imports {
		before := statistics
		log_to(new(Log_Entry))
		is_broken |= !collect_package(other, &all_procs, &definitions)
		statistics = before
	}
	if is_broken || !collect_package(pkg, &all_procs, &definitions) do return false
	for theorem in all_procs {
		conditions: [dynamic]^ast.Expr
		append(&conditions, ..theorem.lit.where_clauses)
		for clause in theorem.spec.clauses do append(&conditions, ..clause.conditions)
		theorem.lit.where_clauses = conditions[:]
	}
	for type in definitions.types do if type.in_odin != nil do append(&verifier.file.decls, type.in_odin)
	find_names(&definitions)
	rename_code()
	for theorem in all_procs {
		has_clauses := theorem.is_marked || len(theorem.spec.clauses) > 0 || theorem.spec.broken || theorem.is_outdated || len(theorem.loops) > 0 || len(theorem.ghosts) > 0
		append(&procs if has_clauses else &others, theorem)
	}
	known: Spec
	parse_clauses(&known, built_ins.header, built_ins.header_line)
	for list in ([3][]^Pred{known.preds[:], known.groups[:], known.axioms[:]}) do for pred in list do pred.is_built_in = true
	#reverse for axiom, i in known.axioms do if !has_use(axiom, &definitions, all_procs[:]) do ordered_remove(&known.axioms, i)
	for type in known.types do append(&verifier.file.decls, type.in_odin)
	add_definitions(&definitions, known.definitions)
	verifier.definitions = definitions
	rename_definitions(&definitions)
	for theorem in all_procs do rename_theorem(theorem)
	if verifier.has_missing_names do return false
	names: map[string]bool
	repeated := false
	named_ones := all_named(&definitions)
	for named, i in named_ones {
		if names[named.name] do tell(.Not_Verified, named.line, "", "'%s' is defined more than once", named.name)
		else if named.kind == .Pred do for other in named_ones[:i] do if other.name == named.name && source_of(other.line) == source_of(named.line) {
			keyword := "func" if strings.contains(named.text, ":: func") else "pred"
			tell(.Not_Verified, named.line, "", "'%s' is defined more than once. As in Odin each one needs a name of its own, and a group can have all of them: %s :: %s{{%s_of_int, %s_of_string}}", named.name, named.name, keyword, named.name, named.name)
			repeated = true
			break
		}
		repeated |= names[named.name]
		names[named.name] |= named.kind != .Pred
	}
	for group in definitions.groups do for member in group.body.children do if !names_something(definitions, member.text) {
		known := make([]string, len(named_ones))
		for named, i in named_ones do known[i] = named.name
		tell(.Not_Verified, member.line, "", "there is no '%s' for the group '%s'%s", name_in_file(member.text), name_in_file(group.name), did_you_mean(member.text, known))
		repeated = true
	}
	if repeated do return false
	for ghost in definitions.ghosts do for value_decl in value_decls() do for name in value_decl.names do if plain_name(name) == ghost.name {
		tell(.Not_Verified, ghost.place.line, "", "there is something else with the name '%s'", ghost.name)
		return false
	}
	slice.sort_by(definitions.lemmas[:], proc(a, b: ^Pred) -> bool {
		first, second := source_of(a.place.line), source_of(b.place.line)
		if first != second do return uintptr(first) < uintptr(second)
		return a.place.line < b.place.line || a.place.line == b.place.line && a.place.pos < b.place.pos
	})
	new_theorem :: proc(lemma: ^Pred) -> ^Theorem {
		theorem := new(Theorem)
		theorem.key, theorem.name, theorem.lemma = lemma.name, without_file(lemma.name), lemma
		return theorem
	}
	lemmas: [dynamic]^Theorem
	for lemma in definitions.lemmas do append(&lemmas, new_theorem(lemma))
	axioms: ^Theorem
	for axiom in definitions.axioms do if !axiom.is_built_in do axioms = new_theorem(new_clone(Pred{name = AXIOMS, place = axiom.place, text = AXIOMS}))
	if axioms != nil do axioms.is_about_axioms = true
	verifier^ = Verifier{path = pkg.path, key = pkg.key, file = verifier.file, sources = verifier.sources, procs = procs[:], lemma_theorems = lemmas[:], definitions = definitions}
	complete_calls()
	pass_package_variables(slice.concatenate([][]^Theorem{procs[:], others[:]}))
	for list in ([3][]^Pred{verifier.preds[:], verifier.axioms[:], verifier.lemmas[:]}) do for pred in list do narrow_meanings(pred)
	for pred in verifier.preds do read_as_forall(pred)
	for pred in verifier.preds do guess_decreases(pred)
	find_called_in_preds()
	add_visits(verifier.preds[:])
	find_groups(verifier.preds[:])
	find_procedures_in_clauses(others[:])
	sort_lemmas()
	for lemma in verifier.lemma_theorems do lemma.circles = preds_in_circles(lemma.lemma)
	for lemma in verifier.lemma_theorems do for other in verifier.lemma_theorems do lemma.has_partner ||= lemma != other && belong_together(lemma, other)
	for theorem in verifier.procs {
		verifier.theorem = theorem
		// Loading a package can discover unrelated signatures in sibling files.
		// If a requested proof needs an unsupported callee it reports that at the call.
		verifier.is_quiet = !source_of(theorem.line).is_asked
		theorem.supported = read_signature(theorem)
	}
	verifier.is_quiet = true
	for helper in verifier.helpers do helper.supported = read_signature(helper)
	verifier.is_quiet = false
	if !read_ghosts() do return false
	// a procedure that calls one that changes a slice or a ghost variable does it too
	for list in ([2][]^Theorem{verifier.procs, verifier.helpers}) do for theorem in list do if !theorem.trusted do theorem.changes = new(Changes)
	for changed := true; changed; {
		changed = false
		for list in ([2][]^Theorem{verifier.procs, verifier.helpers}) do for theorem in list {
			verifier.theorem = theorem
			changes := Changes{}
			find_changes(&changes, theorem.lit.body)
			if !theorem.trusted {
				count :: proc(changes: ^Changes) -> int { return len(changes.fields) + len(changes.deleted) + len(changes.contents) + len(changes.longer) + len(changes.is_whole) + len(changes.by_another_name) + len(changes.through) + len(changes.deep) + len(changes.replaced) if changes != nil else 0 }
				before := count(theorem.changes)
				theorem.changes = new_clone(changes)
				if count(theorem.changes) != before do changed = true
			}
			if find_changed_ghosts(theorem, changes) do changed = true
			for param in theorem.params do if name := param.name; param.type.kind == .Slice {
				is_resized := param.type.is_dynamic && changes.lengths[name]
				is_changed := is_resized || changes.elements[name] || changes.through[name]
				if is_resized && !theorem.resized[name] do theorem.resized[name], changed = true, true
				if is_changed && !theorem.changed[name] do theorem.changed[name], changed = true, true
			}
		}
	}
	// Compute this after the fixed point, so writes through helpers count.
	for list in ([2][]^Theorem{verifier.procs, verifier.helpers}) do for theorem in list {
		if len(theorem.changed) == 0 || theorem.trusted || theorem.lit.body == nil do continue
		for param in theorem.params do if param.type.kind == .Slice && !theorem.changed[param.name] && only_uses_length(theorem, param.name) {
			theorem.length_only[param.name] = true
		}
	}
	if axioms != nil do append(&verifier.without_code, axioms)
	append(&verifier.without_code, ..unused_definitions())
	verifier.about_axioms = axioms
	open_cache(reads_cache()) // it reads what all of them are about
	check_procedures_in_clauses()
	all: [dynamic]^Theorem
	for list in ([2][]^Theorem{verifier.lemma_theorems, verifier.procs}) do for theorem in list {
		theorem.owner = pkg
		if other := source_of(line_of(theorem)).owner; other != pkg do theorem.real = find_real(other, theorem)
		if theorem.real == nil do append(&all, theorem)
	}
	for theorem in verifier.without_code {
		theorem.owner = pkg
		append(&all, theorem)
	}
	verifier.all = all[:]
	add_lemmas_from_cache(pkg)
	return true
}

collect_package :: proc(pkg: ^Package, all_procs: ^[dynamic]^Theorem, definitions: ^Definitions) -> bool {
	file := verifier.file
	used_comments: map[^ast.Comment_Group]bool
	first := len(all_procs)
	for value_decl in value_decls() do if source_of(value_decl.pos.line).owner == pkg {
		for value, i in value_decl.values {
			proc_lit, is_proc := value.derived_expr.(^ast.Proc_Lit)
			if _, is_struct := value.derived_expr.(^ast.Struct_Type); is_struct && value_decl.docs != nil && has_verif(value_decl.docs) {
				used_comments[value_decl.docs] = true
				spec := parse_spec(value_decl.docs)
				add_definitions(definitions, spec.definitions)
				for clause in spec.clauses do if clause.type != .Invariant {
					tell(.Not_Verified, clause.line, "", "a struct can only have invariants")
					spec.broken = true
				}
				if spec.broken do return false
				append(&definitions.type_invariants, Type_Invariant{plain_name(value_decl.names[i]), spec.clauses[:]})
			}
			if !is_proc || proc_lit.body == nil do continue
			theorem := new(Theorem)
			theorem.name = value_decl.names[i].derived_expr.(^ast.Ident).name
			theorem.lit = proc_lit
			// The parser of core:odin doesn't see the $T in ^List($T)
			proc_lit.type.generic ||= len(find_all(proc_lit.type, ^ast.Poly_Type)) > 0
			theorem.offset, theorem.line = value_decl.names[i].pos.offset, value_decl.names[i].pos.line
			if value_decl.docs != nil {
				used_comments[value_decl.docs] = true
				theorem.spec = parse_spec(value_decl.docs)
				add_definitions(definitions, theorem.spec.definitions)
				for comment in value_decl.docs.list do theorem.is_marked ||= strings.trim_space(strings.trim_prefix(comment.text, "//")) == "@Verif"
			}
			append(all_procs, theorem)
			if len(theorem.spec.clauses) == 0 && !theorem.spec.broken && !theorem.is_marked do continue
			loops := find_loops(proc_lit.body)
			for comments in file.comments {
				offset := comments.pos.offset
				if offset < proc_lit.body.pos.offset || offset > proc_lit.body.end.offset || !has_verif(comments) || is_moved_out(proc_lit, comments) do continue
				used_comments[comments] = true
				inside := parse_spec(comments)
				add_definitions(definitions, inside.definitions)
				loop: ^ast.Stmt
				for other in loops do if comments_above(file, other.pos.line) == comments do loop = other
				ghost := Ghost{offset = offset}
				rest := Spec{broken = inside.broken}
				for clause in inside.clauses {
					if clause.type == .Assert || clause.type == .Use || clause.type == .Label || clause.type == .Ghost do append(&ghost.clauses, clause)
					else do append(&rest.clauses, clause)
				}
				append(&theorem.ghosts, ghost)
				if loop != nil do theorem.loops[loop.pos.offset] = rest
				else if len(rest.clauses) > 0 || rest.broken {
					if !rest.broken {
						tell(.Not_Verified, comments.pos.line, "", "there is no loop right below, so only assert, use, label and ghost can be here. A requires or ensures belongs above the procedure")
						for other in loops do if other.pos.offset < offset && offset < other.end.offset do detail("the invariants of a loop are above it, before the 'for' on line %d", line_in_file(other.pos.line))
					}
					theorem.spec.broken = true
				}
			}
		}
	}
	for comments in file.comments {
		if used_comments[comments] || !has_verif(comments) || source_of(comments.pos.line).owner != pkg do continue
		spec := parse_spec(comments)
		add_definitions(definitions, spec.definitions)
		if spec.broken do statistics.broken += 1
		else if len(spec.clauses) > 0 {
			around := ""
			for value_decl in value_decls() do for value, i in value_decl.values do if lit, is_proc := value.derived_expr.(^ast.Proc_Lit); is_proc && lit.pos.offset < comments.pos.offset && comments.pos.offset < lit.end.offset do around = plain_name(value_decl.names[i])
			if around != "" do tell(.Not_Verified, comments.list[0].pos.line, "", "these clauses are in '%s', and nobody looks into it, because it has no clauses of its own. Something like '// @Verif ensures true' above it is enough", name_in_file(around))
			else do tell(.Not_Verified, comments.list[0].pos.line, "", "these clauses belong to nothing. A @Verif comment has to be right above a procedure or a loop, without an empty line")
			statistics.broken += 1
		}
	}
	tokens := code_tokens(file) if len(pkg.blocks) > 0 else nil
	for block in pkg.blocks do attach_block(block, tokens, all_procs[first:], definitions)
	for proofs in pkg.proof_files do if proofs.header != "" {
		spec: Spec
		parse_clauses(&spec, proofs.header, proofs.header_line)
		add_definitions(definitions, spec.definitions)
		if spec.broken do statistics.broken += 1
		else if len(spec.clauses) > 0 {
			tell(.Not_Verified, spec.clauses[0].line, "", "this belongs to no code, there has to be a @(Verify=path:procedure) above it")
			statistics.broken += 1
		}
	}
	write_new_places()
	return true
}

find_real :: proc(owner: ^Package, theorem: ^Theorem) -> ^Theorem {
	for other in owner.verifier.all do if (other.lemma == nil) == (theorem.lemma == nil) && theorem.key[len(owner.prefix):] == other.key do return other
	return nil
}

// A lemma can only use the ones before it. In a package the order of the files doesn't matter, so the ones that are used go to the front.
sort_lemmas :: proc() {
	add :: proc(sorted: ^[dynamic]^Theorem, seen: ^map[^Theorem]bool, lemma: ^Theorem) {
		if seen[lemma] do return
		seen[lemma] = true
		for used in verifier.lemma_theorems do if lemma.needs[used] && !used.needs[lemma] do add(sorted, seen, used)
		append(sorted, lemma)
	}
	sorted: [dynamic]^Theorem
	seen: map[^Theorem]bool
	for lemma in verifier.lemma_theorems do add(&sorted, &seen, lemma)
	verifier.lemma_theorems = sorted[:]
}
