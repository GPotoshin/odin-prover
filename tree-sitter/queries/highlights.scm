; Where two patterns fit, the later one counts.

(identifier) @variable

(comment) @comment @spell

(verif_mark) @keyword.directive
(real_mark) @keyword.directive
(directive) @keyword.directive
"#Real" @keyword.directive

; Clauses

[
  "requires" "ensures" "invariant" "decreases" "modifies" "assert" "use" "label" "ghost" "witness" "where"
  "proof"
] @keyword

(trusted_clause) @keyword.exception

["contract" "pred" "func" "lemma" "axiom"] @keyword.function
["struct" "enum" "union" "map" "proc" "type"] @keyword.type
["package" "import"] @keyword.import
["loop"] @keyword.repeat
["before" "using"] @keyword.modifier
["if" "else" "switch" "case"] @keyword.conditional
["return"] @keyword.return
["forall" "exists" "in" "not_in" "transmute"] @keyword.operator
["verify" "Verify" "code" "opaque" "abstract"] @attribute

; Names

(package_declaration name: (identifier) @module)
(import_declaration name: (identifier) @module)
(contract name: (identifier) @function)
(pred_definition name: (identifier) @function)
(func_definition name: (identifier) @function)
(lemma_definition name: (identifier) @function)
(axiom_definition name: (identifier) @function)
(group_definition name: (identifier) @function)
(group_definition member: (identifier) @function)
(group_definition member: (qualified_name name: (identifier) @function))
(type_definition name: (identifier) @type.definition)
(constant_definition name: (identifier) @constant)
(label_clause name: (identifier) @label)
(loop_part loop: (identifier) @label)
(parameter name: (identifier) @variable.parameter)
(field name: (identifier) @variable.member)
(enum_type name: (identifier) @constant)
(field_expression field: (identifier) @variable.member)
(element key: (identifier) @variable.member)
(enum_value (identifier) @constant)

(call function: (identifier) @function.call)
(call function: (field_expression field: (identifier) @function.call))
(struct_literal type: (identifier) @type)

((call function: (identifier) @function.builtin)
  (#any-of? @function.builtin
    "old" "at" "len" "cap" "abs" "min" "max" "clamp" "size_of" "unchanged" "fits" "visits" "is_pure" "is_disjoint"
    "count_equal" "with_element" "heap_false_count" "is_swapped" "is_permutation"
    "exp" "ln" "log2" "sqrt" "cos" "real" "imag" "conj" "floor_zahl"
    ; from built_in.1prover
    "is_sorted" "is_sorted_by" "is_sorted_part" "is_sorted_slice" "is_sorted_down" "is_sorted_down_part" "is_sorted_down_slice"
    "is_unique" "is_prefix" "is_suffix" "is_subsequence" "is_strict_weak_order"
    "sum" "product" "min_value" "max_value" "list_element" "list_front" "list_joined" "list_length" "list_rest"
    "gets_near" "stays_near" "tends_to" "gets_together" "stays_together" "is_cauchy" "cauchy_has_limit"))
((identifier) @variable.builtin
  (#eq? @variable.builtin "result"))

; Types

(type_name (identifier) @type)
(type_name (qualified_name package: (identifier) @module name: (identifier) @type))
(generic_type name: (identifier) @type)
(polymorphic_type name: (identifier) @type)
((identifier) @type.builtin
  (#any-of? @type.builtin
    "Zahl" "Nat" "Real" "Complex"
    "int" "i8" "i16" "i32" "i64" "i128" "uint" "u8" "u16" "u32" "u64" "u128" "uintptr"
    "f16" "f32" "f64" "complex32" "complex64" "complex128"
    "bool" "string" "string16" "cstring" "rune" "byte" "rawptr" "typeid"))

; Values

(integer) @number
(float) @number.float
(boolean) @boolean
(nil) @constant.builtin
(string) @string
(rune) @character
(path) @string.special.path
(verify_attribute path: (string) @string.special.path)

; Operators

[
  "==>" "||" "&&" "==" "!=" ">=" ">" "<=" "<" "+" "-" "|" "~" "*" "/" "%" "%%" "&" "&~" "<<" ">>" "!" "^"
  "..<" "..=" ".." "?" "=" ":=" "+=" "-=" "*=" "->" "$"
] @operator

["(" ")" "[" "]" "{" "}"] @punctuation.bracket
["," ";" ":" "::" "." "@"] @punctuation.delimiter
