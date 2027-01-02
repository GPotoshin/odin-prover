# string_search

[string_search](https://toccata.gitlabpages.inria.fr/toccata/gallery/string_search.en.html). Searching a text with the table of bad shifts.

## What was in the way

- The two lemmas `shift` and `no_shift` of the original say that the table jumps over no occurrence. Here they are `mismatch` and `skipped`, about `matches(pat, text, j)` and not about parts of strings.
- `search` took 5 to 26 s, and ran out of its budget with some seeds. Two things made it steady at 0.3 s. `matches` is `@(opaque)`, so the step "no match before `i`, none up to `i + step`" doesn't look into it. And `skipped` names the index the way it is used, `len(pat) - (j - i)`, with one `assert` that goes from one form to the other.
