# three_colors

V. Chvátal's art gallery theorem, in the proof of S. Fisk (1978): a polygon with diagonals that don't cross has three colors, so n / 3 guards see all of it.

Fisk cuts the polygon into triangles and takes one off after the other. Here the diagonals can be any, and the part between two connected corners is split at the last neighbor of the first one. So there is
no data structure for a triangulation, and the code is the induction. Only corners and connections occur: that every polygon can be cut into triangles, and that a guard in a corner sees all of its triangle, is geometry and isn't shown.

## What was in the way

- The search for the last neighbor needs three invariants: that it stays inside, that it is a neighbor, and that there is no later one in what was looked at. None of them is guessed, and without them nobody knows why no diagonal leads over `m`.
- The corners of one color are collected in a loop. That each of them is in the result had to be said, and also how many there are.
- `i in result` doesn't work for a slice, as in Odin. It is `exists guard in result :: guard == i`.
- `crossing_diagonals_wrong` in [wrong](../wrong/three_colors/three_colors.odin) is only `NOT PROVED`, although the diagonals 0-2 and 1-3 with l = 0 and r = 3 break it. Of 130,000 inputs 130 satisfy the `requires`, and none of them was that one.
