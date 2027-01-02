# five_colors

The theorem about five colors, in the proof of C. Thomassen (Every planar graph is 5-choosable, 1994). His induction goes over the border of a part of the plane that is cut into triangles, and the code is this induction.

## The description

A planar graph isn't given by its corners and sides, but by how it is taken apart: a `Region` is a side p-q, or a corner with its triangles and the two smaller regions behind them. `is_region` is what has to be true for it. With that Thomassen's two cases are one. If the next corner has a side to another corner of the border then `beside` is what this side cuts off, and otherwise it is only one side.

What is proved about it:

- Euler's formula, `euler`. So n corners have at most 3 n - 6 sides, and five corners that are all connected are no region. `corners` and `sides` count along the description. That nothing is counted twice follows from `is_region`, but isn't a clause.

What isn't proved is geometry:

- Every planar graph is a part of a region. One has to add sides until there are only triangles, and then take it apart corner by corner.
- [examples.odin](examples.odin) does the second part with random drawings. In 40,000 of them with 3 to 42 corners `is_region` was true, the border was the one of the drawing, and each side was there once.

## What was in the way

- At first `color` had three `use` and three `assert`. The audit said that four of them aren't needed. With all six it took 8 s of work, with some of them up to 26 s, and without any 4 s. So now there are none.
- `around_corner` is the picture in three clauses. Four more looked useful and weren't. Leaving out three of these four wasn't proved in 15 s, and leaving out all four takes 5 s. So fewer clauses can be better, and one has to try it.
- The `assert` in `set_all` says that the first corner of a list is in the list. Without it the index isn't known to be inside.
- None of the false claims in [wrong](../wrong/five_colors/five_colors.odin) gets a counterexample. Random trees are almost never regions: for three of the claims none of 65,100 inputs satisfied the `requires`, and for the others the search ended before.
