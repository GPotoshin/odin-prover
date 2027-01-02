[
  (contract)
  (loop_part)
  (before_part)
  (body)
  (lemma_body)
  (proof_block)
  (switch_expression)
  (case)
  (function_literal)
  (struct_type)
  (enum_type)
  (union_type)
  (parameters)
  (parenthesized)
  (call)
] @indent.begin

["}" ")" "]"] @indent.branch @indent.end
"case" @indent.branch

; @(verify = "...") stands on a line of its own, and the name below it isn't inside of anything
(contract (verify_attribute) . name: (identifier) @indent.branch)

(comment) @indent.auto
