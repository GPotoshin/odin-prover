# Negative controls

These contracts deliberately make false claims, and [STATUS.md](../STATUS.md) counts them. A counterexample is the
strongest answer. An inconclusive search or an unsupported feature must also
stay out of the proved set. `make wrong` checks the inventory by source file
and name in three modes, with the defaults, without examples, and without
examples or automatic lemmas. A missing result, a timeout or a proof of a
false claim fails the check. The unannotated `check_status_wrong` runs native
assertions and has no proposition of its own.

The helper lemmas `is_there` and `none_is_less` in `strings.odin` can depend on
`down_wrong`, which is deliberately false. When that dependency fails, both
helpers must remain unproved. They are reported separately from the negative
controls. Disabling automatic lemmas can leave other helpers without their
induction steps. So in that mode only the false claims are checked.

`language/` is about the clauses themselves: a name that is captured, an operation that isn't defined, a sum that overflows, a write that `modifies`
doesn't allow, a witness that nobody has, a contract that finds no code. For most of them the right answer is an error in the clause.

`reals/` is about `#Real` and the notes on floats. What is right for every number and wrong for a NaN is not in there, because it is proved with the
note "if no float is NaN or infinite". These examples are in `test/reals/only_numbers.odin`.

## Still open

- `is_there` is not proved: without down_wrong
- `none_is_less` is not proved: without down_wrong
