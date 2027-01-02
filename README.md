> **DISCLAIMER: This project is 100% VIBECODED. It was built for recreational purposes during vacations. It is experimental, unfinished, and not suitable for production, safety-critical, security, academic, or commercial use. Do not rely on its proofs without independent review.**

# 1prover

1prover checks [Odin](https://odin-lang.org/) procedures against contracts. Write the contract in an `@Verif` comment or a separate `.1prover` file. The verifier follows the code symbolically, searches for loop invariants and asks Z3 to check the resulting obligations. When it finds a possible bug, it can run the Odin code to show an input that breaks the contract.

Build from the repository root with Odin and Z3 installed. See [Running it](#running-it) for the library path and flags.

```sh
make release
./1prover test/max.odin -show:results
./1prover test/binary_search.odin -show:invariants
./1prover test/wrong -only:pop_wrong    # expected counterexample, exit 1
```

Read the conditions beside a proof. Use `-strict` to reject conditional proofs. An open search tells you what remains to show. A type error tells you which expression to fix before a proof can succeed.

[Language examples](test/language/) · [Suite results](test/STATUS.md) · [Odin library contracts](collections/README.md) · [Self-verification](1prover_formalisation/FRICTIONS.md) · [Architecture](ARCHITECTURE.md) · [Open tasks](TASKS.md) · [Contributing](GUIDE.md) · [Project report](REPORT.md)

## A first contract

`requires` states what the caller must establish. `ensures` states what the procedure must establish on return. Here there is no precondition, so the proof covers every pair of `int` values and both branches.

```odin
/* @Verif
ensures (max(a, b) == a && a > b) || (max(a, b) == b && a <= b)
*/
max :: proc(a, b: int) -> int {
    if a > b do return a
    return b
}
```

## Slices, positions and `old`

A slice carries its length into the clauses, so a bound is a `requires` like any other. `old(a)` is the slice as it was on entry, and `forall` is a claim about every index. `is_permutation` is built in.

```odin
/* @Verif
requires i in 0..<len(a) && j in 0..<len(a)
modifies a[i], a[j]
ensures a[i] == old(a[j]) && a[j] == old(a[i])
ensures is_permutation(old(a), a)
*/
swap :: proc(a: []int, i, j: int) {
    v := a[i]
    a[i] = a[j]
    a[j] = v
}
```

The `requires` is a check, not an assumption: every call of `swap` has to establish it, and `swap` itself may then index without a bounds obligation.

`old(a[j])` is about everything at the beginning, the index too, and `old(a)[j]` is the old slice at the index that `j` has now. What didn't exist yet, like the result or a local variable, can't be in an `old`.

### What it writes, and what it leaves alone

`modifies` is optional and it is checked: every write that a caller could see has to be at one of these places, also through another name, in a part, in what is called, and also if the old value comes back later. The places are the ones at the beginning. In return nobody has to write that everything else stays as it was. The caller knows it, and so does every loop in there:

```odin
/* @Verif
requires 0 <= from && from <= to && to <= len(a)
modifies a[from:to]
ensures forall k in from..<to :: a[k] == 0
*/
clear_part :: proc(a: []int, from, to: int) {
    for i in from..<to do a[i] = 0
}

// @Verif requires len(a) == 10
// @Verif ensures a[9] == old(a[9])
first_half :: proc(a: []int) { clear_part(a, 0, 5) }
```

A place names storage through a parameter or a package variable. You can narrow it to a field, element or range, as in `account.balance`, `m[key]` or `tree.children[:]`. A `modifies` clause restricts writes even when a procedure restores the original value before returning.

The same rules apply to [package state](test/language/package_variables/state.odin). For instance, a byte emitter can promise to advance the program counter while leaving the register count alone.

```odin
Emitter :: struct { pc: u32, reg: i32 }
g: Emitter

// @Verif requires g.pc < 100
// @Verif modifies g.pc
// @Verif ensures g.pc == old(g.pc) + 1
byte_out :: proc() { g.pc += 1 }
```

## Pointers, parts and `using`: other names for a place

`p := &x`, `s := a[1:4]`, `using v`, `for &x in a` and `for k, &v in m` copy nothing in Odin, and nothing here: each of them is another name for a place in a variable. What is written through one of them is there when it is read through any other.

```odin
// @Verif ensures p^ == old(p^) + 1
// @Verif requires p^ < 1000
increase :: proc(p: ^int) { p^ += 1 }

// @Verif requires 0 <= n && n < 100
// @Verif ensures result == {n + 1, 7, 7}
places :: proc(n: int) -> [3]int {
    a := [3]int{n, 2, 3}
    increase(&a[0])
    part := a[1:]
    for &x in part do x = 7
    return a
}
```

In a clause, `p^` reads the current value and `old(p^)` reads its entry value. When a call needs two distinct writable places, `swap(&a[i], &a[j])` needs `i != j`. For slices, `is_disjoint(a, b)` states that the ranges do not overlap.

Copying a slice copies its header. A write through one view can still change what the other reads. See [slice fields and returned views](test/language/places/loops_over_fields.odin) and [slices of fixed arrays](test/language/arrays/arrays.odin). Storage released by `delete` or `free` can no longer be used.

## Loops: you say what ends, it works out the rest

The only thing written here is the measure. The invariants that the search needs were never written down: `-show:invariants` prints them.

```odin
/* @Verif
is_sorted :: pred(s: []int) { forall i in 0..<len(s), j in i..<len(s) :: s[i] <= s[j] }
*/

/* @Verif
requires is_sorted(arr)
ensures res in -1..< len(arr)
ensures res != -1 ==> arr[res] == key
ensures res == -1 ==> (forall k in 0..<len(arr) :: arr[k] != key)
*/
binary_search :: proc(arr: []int, key: int) -> (res: int) {
    low: int
    high := len(arr) - 1
    res = -1
    // @Verif decreases high - low + 1 if res == -1 else 0
    for low <= high && res == -1 {
        mid := low + (high - low) / 2
        if arr[mid] == key {
            res = mid
        } else if arr[mid] < key {
            low = mid + 1
        } else {
            high = mid - 1
        }
    }
    return
}
```

`./1prover test/binary_search.odin -show:invariants` says what it found, in its own words:

```text
test/binary_search.odin:21: FOUND in binary_search: invariant -1 <= res (with 'res' being what the procedure returns at the end)
test/binary_search.odin:21: FOUND in binary_search: invariant res < len(arr) (with 'res' being what the procedure returns at the end)
test/binary_search.odin:21: FOUND in binary_search: invariant low isn't less than before the loop
test/binary_search.odin:21: FOUND in binary_search: invariant !(arr[#cut] == key) && arr[#cut] < key, for what low has cut off
test/binary_search.odin:21: FOUND in binary_search: invariant !(arr[#cut] == key) && !(arr[#cut] < key), for what high has cut off
```

Written-down invariants work the same way, and several can belong to one loop: [selection_sort](test/selection_sort.odin) carries two through its inner loop.

## Recursion, predicates and lemmas

`pred` is true or false and `func` is any other value. Both exist only in clauses, with `if`/`else` and recursion of their own. `lemma` is a statement with a proof obligation, proved once and then used by name. `use` puts one into a proof, `assert` states something the prover has to confirm before going on.

```odin
/* @Verif
power :: func(x, n: Zahl) -> Zahl { 1 if n <= 0 else x * power(x, n - 1) }
powers_fit :: pred(x, n: Zahl) { forall k in 0..=n :: abs(power(x, k)) <= max(int) }

halve :: lemma(q, e: Zahl) {
    requires q >= 1 && e > 0
    ensures (2 * q) * (e / 2) == q * e - (q if e % 2 == 1 else 0)
}

factor_bound :: lemma(q, e: Nat) { requires 1 <= e ensures q <= q * e }
of_sum :: lemma(x: Zahl, n, m: Nat) { ensures power(x, n + m) == power(x, n) * power(x, m) }
*/

// @Verif requires 0 <= n && powers_fit(x, n)
// @Verif ensures result == power(x, n)
fast_exp :: proc(x, n: int) -> int {
    if n == 0 do return 1
    half := n / 2
    r := fast_exp(x, half)
    // @Verif use of_sum(x, half, half)
    // @Verif assert 2 * half <= n && abs(power(x, 2 * half)) <= max(int)
    square := r * r
    if n % 2 == 0 do return square
    // @Verif assert n - 1 == 2 * half && power(x, n) == Zahl(square) * x
    return square * x
}
```

Two number types do the work that machine integers cannot: `Zahl` is a mathematical integer, so `power` never wraps, and `Nat` is a `Zahl` known to be at least zero, which is what makes `powers_fit` meaningful.

For an exact `Real` value x, `floor_zahl(x)` gives the greatest `Zahl` at most x. For example, `floor_zahl(-1.25) == -2`. Use `floor_zahl(x) + 1` to choose an integer strictly above x. See the [exact arithmetic tests](test/language/proofs/exact.1prover). That a sequence has a limit if its elements get together is an axiom, `cauchy_has_limit`. Only what [uses it](test/language/types/limits/limits.1prover) relies on it.

A `@(abstract)` one has no body: nothing is known about it but its type. When a proof needs its steps written down, they can go into a block. Each one is checked, and what is known inside of an `if` stays in there:

```odin
/* @Verif
double_power :: lemma(x: Zahl, n: Nat) {
    ensures power(x, 2 * n) == power(x, n) * power(x, n)
    proof {
        if n > 0 {
            use of_sum(x, n, n)
            assert n + n == 2 * n
        }
    }
}
*/
```

A name in such a block is also a value that the lemma can use where it says that something exists. Steps can stand in one line with `;`, and `else if` works as in Odin:

```odin
/* @Verif
midpoint :: lemma(a, b: Real) {
    requires a < b
    ensures exists m: Real :: a < m && m < b && m - a == b - m
    proof { m := (a + b) / 2 }
}
*/
```

A pred that only counts through a range is read as a `forall`, so it needs no lemma and no induction. These three say the same, and for a sort [all of them work](test/language/clauses/counting_preds/counting_preds.1prover):

```odin
/* @Verif
by_steps :: pred(a: []int, l, u: int) { l + 1 >= u || a[l] <= a[l + 1] && by_steps(a, l + 1, u) }
by_neighbours :: pred(a: []int, l, u: int) { forall k in l..<u - 1 :: a[k] <= a[k + 1] }
by_pairs :: pred(a: []int, l, u: int) { forall i in l..<u, j in i..<u :: a[i] <= a[j] }

all_the_same :: lemma(a: []int, l, u: int) {
    requires 0 <= l && l <= u && u <= len(a)
    ensures (by_steps(a, l, u) == by_neighbours(a, l, u)) && (by_neighbours(a, l, u) == by_pairs(a, l, u))
}
*/
```

### Explicit types in proofs

Give each parameter of a `pred`, `func` or `lemma` a type. Parameters can share one, as in `x, y: int`. A `pred` returns a boolean. A `func` declares its result with `->`. For generic definitions, `$T` binds a type and `$N` can bind an array length. Later uses of those names omit the dollar sign.

```odin
/* @Verif
all_equal :: pred(a: [$N]$T, x: T) {
    forall i in 0..<N :: a[i] == x
}
*/

// @Verif requires all_equal(a, 3) && all_equal(b, true)
// @Verif ensures a[2] == 3 && b[1]
check_arrays :: proc(a: [3]int, b: [2]bool) {}
```

The first call binds `N` to 3 and `T` to `int`. The second binds them to 2 and `bool`. Use `where` to constrain [generic definitions](test/language/typed_definitions/typed_definitions.odin). For overloads, give each definition a name and collect them in a group, as in [`size :: func{size_of_queue, size_behind}`](test/toccata/queue_two_lists/queue_two_lists.odin). Lemmas can form a group too: `use about_size(x)` takes the one whose types fit.

A `func` calculates in its type like the code does: if `double :: func(x: $T) -> T { x + x }` gets the `u8` 200, it is 144. `double(Zahl(x))` is 400.

A definition is also checked if nobody uses it. What is wrong in it is an error, as in Odin.

An untyped literal such as `1` can fit a `u8` parameter. Writing `int(1)` fixes its type, so passing it to that parameter requires a conversion. Likewise, comparing `i8` and `u8` parameters requires a common type even when both arguments happen to be `1`. Callback arguments must match the full procedure signature.

### What everybody can use

[built_in.1prover](built_in.1prover) defines `is_sorted`, `is_permutation`, `is_swapped`, `is_unique`, `is_prefix`, `is_suffix`, `is_subsequence`, `sum`, `product`, `min_value`, `max_value`, `count_equal(a, x, from, to)` and `with_element(a, i, x)`. `unchanged(x)` is `x == old(x)`, and `fits(T, x)` says that a number fits into a type. Sums and products are a `Zahl`, so they never overflow. A loop that adds up everything needs no invariant:

```odin
// @Verif requires forall i in 0..=len(a) :: fits(int, sum(a[:i]))
// @Verif ensures result == sum(a)
total :: proc(a: []int) -> (result: int) {
    for x in a do result += x
    return
}
```

Whoever defines something with one of these names means that one.

### `a + 1` is what Odin calculates

In a clause a sum has the type that it has in the code, so for an `int` or a `u8` it can overflow there too. Where it is compared with an exact number both readings would be possible, and then it has to be shown that they are the same. If they aren't, the message has both ways to write it: `Zahl(a) + 1` is exact, and `Zahl(a + 1)` is what the code gets.

Every operation in a `requires`, an `ensures` or an `assert` also needs a value: `ensures a[0] == a[0]` isn't proved, because `a` can be empty. What stands before it counts, so `len(a) > 0 ==> a[0] == a[0]` is fine.

### Shorter clauses

A parameter of a `pred`, a `func` or a `lemma` can have a value, as in Odin. After `in` and `not_in` there can be a range. A `pred` can speak about a variable of the package, and then it is about what that has where the `pred` is used:

```odin
free: int

/* @Verif
at_least :: pred(a: []int, n: int, from := 0) { forall k in from..<len(a) :: a[k] >= n }
has_room :: pred(n: int) { n in 0..=free }
*/

// @Verif requires has_room(n)
// @Verif ensures free == old(free) - n && !has_room(free + 1)
take :: proc(n: int) { free -= n }

// @Verif requires at_least(a, 3)
// @Verif ensures at_least(a, 2, 1) && result == (len(a) not_in 1..=9)
check :: proc(a: []int) -> bool { return len(a) == 0 || len(a) > 9 }
```

More of them are in [short_forms](test/language/clauses/short_forms/short_forms.odin). A `pred` that calls itself only knows its parameters, unless it only counts.

### `forall` and `exists`

Give a quantified variable a domain, as in `forall x in a`, `forall x, i in a`, `forall k in some_map` or `forall i in 0..<n, j in i..<n`. Use `forall x: int` to quantify over a type. Everything after the `::` belongs to the quantifier, so `forall x in a :: x >= 0 && n > 0` says nothing about `n` if `a` is empty. Write `n > 0 && (forall x in a :: x >= 0)` to require both.

## Ghosts: state that exists only in the proof

`ghost` declares a variable the code does not have: here `q` tracks which power `p` currently holds, which is what relates the loop to `power`. It is written before the loop and updated at the end of the body, and the lemmas it `use`s are the ones above, plus `halve` and `factor_bound`.

```odin
// @Verif requires 0 <= n && powers_fit(x, 2 * Zahl(n))
// @Verif ensures result == power(x, n)
fast_exp_by_loop :: proc(x, n: int) -> int {
    r, p, e := 1, x, n
    // @Verif ghost q := Zahl(1)
    // @Verif invariant 0 <= e && e <= n && q >= 1 && q * e <= n && p == power(x, q) && r == power(x, n - q * e)
    for e > 0 {
        // @Verif use factor_bound(q, e)
        // @Verif use halve(q, e)
        // @Verif assert abs(power(x, 2 * q)) <= max(int)
        // @Verif use of_sum(x, q, q)
        // @Verif use of_sum(x, n - q * e, q)
        if e % 2 == 1 {
            // @Verif assert abs(power(x, n - q * e + q)) <= max(int)
            r *= p
        }
        p *= p
        e /= 2
        // @Verif ghost q *= 2
    }
    return r
}
```

A `ghost` outside of a procedure is state that all of them share. If it never changes, it is a `witness`: the procedure is right for every value that its `requires` fits, and who calls it only has to show that there is one.

```odin
/* @Verif
witness n: Nat
requires n < len(a) && a[n] == 7
ensures 0 <= result && result <= n && a[result] == 7
*/
find_7 :: proc(a: []int) -> int {
    for x, i in a do if x == 7 do return i
    return -1
}

// @Verif requires len(a) == 5 && a[2] == 7
// @Verif ensures result <= 2
in_the_middle :: proc(a: []int) -> int { return find_7(a) }
```

Several can stand in one line, and a new one can have a type: `witness low, high: int`, `ghost after: Zahl = x + 1`.

## Sets, existentials and a measure that is not a number

`bit_set` is a value with `card`, `in`, `{}`, `-` and `+`, and a recursion can be measured by how much of the set is left. `exists` says a seating exists, `forall total` says the answer is the largest one.

```odin
GUESTS :: 4
Guests :: bit_set[0..<GUESTS]

/* @Verif
pair :: func(happiness: []int, a, b: int) -> Zahl { Zahl(happiness[a * GUESTS + b]) + happiness[b * GUESTS + a] }

is_seating :: pred(happiness: []int, first, previous: int, left: Guests, total: Zahl) {
    decreases card(left)
    total == pair(happiness, previous, first) if left == {} else
        exists next in 0..<GUESTS :: next in left && is_seating(happiness, first, next, left - {next}, total - pair(happiness, previous, next))
}
*/

// @Verif requires len(happiness) == GUESTS * GUESTS && 0 <= first && first < GUESTS && 0 <= previous && previous < GUESTS
// @Verif requires forall i in 0..<len(happiness) :: -(1 << 50) <= happiness[i] && happiness[i] <= 1 << 50
// @Verif ensures is_seating(happiness, first, previous, left, result) && -(1 << 51) * (card(left) + 1) <= result && result <= (1 << 51) * (card(left) + 1)
// @Verif ensures forall total: Zahl :: is_seating(happiness, first, previous, left, total) ==> total <= result
// @Verif decreases card(left)
best_seating :: proc(happiness: []int, first, previous: int, left: Guests) -> int {
    if left == {} do return happiness[previous * GUESTS + first] + happiness[first * GUESTS + previous]
    best := min(int)
    for next in 0..<GUESTS do if next in left {
        best = max(best, happiness[previous * GUESTS + next] + happiness[next * GUESTS + previous] + best_seating(happiness, first, next, left - {next}))
    }
    return best
}
```

The original is [day13](test/advent/day13.odin), with six guests instead of four.

## Maps

A map is modelled as the pairs that are in it, so `in` and `seen[x]` work in clauses, and `defer delete` is understood. The `requires` is an `exists`: the prover has to know a solution is there before the loop may look for it.

```odin
/* @Verif
requires exists i in 0..<len(nums), j in 0..<len(nums) :: i != j && nums[i] + nums[j] == target
ensures 0 <= result[0] && result[0] < result[1] && result[1] < len(nums)
ensures nums[result[0]] + nums[result[1]] == target
*/
two_sum :: proc(nums: []int, target: int) -> [2]int {
    seen := make(map[int]int)
    defer delete(seen)
    /* @Verif
    invariant forall k in 0..<i :: nums[k] in seen
    invariant forall x: int :: x in seen ==> 0 <= seen[x] && seen[x] < i && nums[seen[x]] == x
    invariant forall j in 0..<i, k in 0..<j :: nums[k] + nums[j] != target
    */
    for i in 0..<len(nums) {
        want := target - nums[i]
        if want in seen do return {seen[want], i}
        seen[nums[i]] = i
    }
    return {}
}
```

A map is a pointer, so after `t := s` a write to `t.m` is also one to `s.m`. 1prover allows one owner for each map, and refuses the copy if one of the two can still be changed. To read from both, or to return a new one, is fine.

A key can be of any type that can be compared: a number, a string, an enum, a struct of those. `len(m)` counts the keys, `delete_key` and `clear` take them out, and in `for k, v in m` every key has its turn once, in an unknown order.

In a map loop invariant, `seen(m)` is the part of the map visited in previous iterations. The [map examples](test/language/maps/maps.odin) use `invariant t == sum(seen(m))` to show that a running total reaches `sum(m)` regardless of iteration order.

## Strings and code units

A `string` is a slice of bytes with the length known, so `len` and `s[i]` are ordinary. Bounds come with it, which is why the empty case has to be written out.

```odin
// @Verif ensures result == (len(s) > 0 && s[0] == c)
starts_with :: proc(s: string, c: u8) -> bool {
    if len(s) == 0 do return false
    return s[0] == c
}
```

`string16` is indexed in UTF-16 code units, and only `len` and indexed reads are allowed on it; surrogates are just numbers, so the contracts of Odin's own `utf16` are arithmetic:

```text
@(verify = "core:unicode/utf16/utf16.odin")
is_surrogate :: contract {
	ensures result == (0xd800 <= r && r < 0xe000)
}
```

## Failure paths

A procedure that returns `!` never comes back. So what is behind `if c.at >= 10 do c->fatal("too far")` can rely on `c.at < 10`, whatever `fatal` does. The `requires` of such a procedure is still checked, and so are its arguments.

`or_return` leaves the procedure with `ok = false` at the point where the call fails, and both sides of it are separate paths. The second call is only reached when the first one succeeds, which is exactly what the second `ensures` says.

```odin
// @Verif ensures ok == (x >= 0) && value == (x % 2 == 0)
flag :: proc(x: int) -> (value: bool, ok: bool) { return x % 2 == 0, x >= 0 }

// Without the first one the second isn't even called.
// @Verif ensures ok == (x >= 0 && (x % 2 != 0 || y >= 0))
right_of_and :: proc(x, y: int) -> (value: bool, ok: bool) {
    value = (flag(x) or_return) && (flag(y) or_return)
    return value, true
}

// @Verif ensures ok == ((x if use_first else y) >= 0)
one_of_two :: proc(use_first: bool, x, y: int) -> (value: bool, ok: bool) {
    value = (flag(x) or_return) if use_first else (flag(y) or_return)
    return value, true
}
```

## The heap: one record, two pointers

The field tag `verif:"heap"` puts the record in a shared heap model, so `a` and `b`, being equal, are the same node and see the same update through `p`.

```odin
Node :: struct {
    next: ^Node `verif:"heap"`,
    kids: []^Node,
}

/* @Verif
requires a != nil && a == b && len(a.kids) > 0
ensures b.next == old(a.kids[0]) && b.kids[0] == nil
*/
take_child :: proc(a, b: ^Node) {
    p := a
    p.next = p.kids[0]
    p.kids[0] = nil
}
```

Every field can be in such a node, also enums, floats, strings, structs and arrays. `new(Node)` and `new_clone(Node{…})` give a node that nobody had before. A pred that follows the links is the smallest set that its body allows, so `is_tree` says that there is no circle, and a loop that goes down in the tree comes to an end. Nobody has to write that down:

```odin
Tree_Node :: struct {
    key:   int,
    left:  ^Tree_Node `verif:"heap"`,
    right: ^Tree_Node `verif:"heap"`,
}

/* @Verif
is_tree :: pred(x: ^Tree_Node) { x == nil || is_tree(x.left) && is_tree(x.right) }
*/

// @Verif requires is_tree(l) && is_tree(r)
// @Verif ensures is_tree(result) && result.key == key
join :: proc(l, r: ^Tree_Node, key: int) -> ^Tree_Node {
    return new_clone(Tree_Node{key = key, left = l, right = r})
}

// @Verif requires is_tree(x)
// @Verif ensures result == nil || result.key == key
find :: proc(x: ^Tree_Node, key: int) -> ^Tree_Node {
    x := x
    for x != nil {
        if key == x.key do return x
        x = x.left if key < x.key else x.right
    }
    return nil
}
```

Trees can change too. Any pointer could lead to any node, so a write to one of them could change every tree. `visits(bst(x, low, high), n)` says that `bst(x, low, high)` looks at the node `n`, and a write to a node that it doesn't look at changes nothing about it. Most of the time nobody has to write that. This is proved as it stands:

```odin
Key_Node :: struct {
    key:   int,
    left:  ^Key_Node `verif:"heap"`,
    right: ^Key_Node `verif:"heap"`,
}

/* @Verif
bst :: pred(x: ^Key_Node, low, high: int) {
    x == nil || low < x.key && x.key < high && bst(x.left, low, x.key) && bst(x.right, x.key, high)
}
*/

// @Verif requires x != nil && x.right != nil && bst(x, low, high)
// @Verif ensures bst(result, low, high)
rotate_left :: proc(x: ^Key_Node, low, high: int) -> ^Key_Node {
    y := x.right
    x.right = y.left
    y.left = x
    return y
}

// @Verif requires bst(x, low, high) && n != nil && n.left == nil && n.right == nil && low < n.key && n.key < high
// @Verif requires !visits(bst(x, low, high), n)
// @Verif ensures bst(result, low, high)
// @Verif ensures forall m: ^Key_Node :: m != nil && m != n && !old(visits(bst(x, low, high), m)) ==> m.right == old(m.right) && m.left == old(m.left)
// @Verif ensures forall m: ^Key_Node :: m.key == old(m.key)
insert :: proc(x, n: ^Key_Node, low, high: int) -> ^Key_Node {
    if x == nil do return n
    if n.key < x.key do x.left = insert(x.left, n, low, x.key)
    else if n.key > x.key do x.right = insert(x.right, n, x.key, high)
    return x
}
```

Both need to know that every key in the tree is between `low` and `high`. Nobody wrote that: `bst` says it about its first node, so it is [guessed for all of them](test/language/heap_nodes/found_lemmas/found_lemmas.odin), proved, and then used.

`insert` calls itself, so it has to say which nodes stay as they were. In such a `forall` about nodes, `m != nil` is needed, because nobody knows a field of `nil`.

The nodes can have links to a parent, a sentinel instead of `nil`, and pointers to other tagged structs, see [red_black](test/language/heap_nodes/red_black/red_black.odin) and [two_kinds](test/language/heap_nodes/two_kinds/two_kinds.odin). The repair after an insertion and after a deletion in a red-black tree is [proved with its colors and the number of black nodes](test/language/heap_nodes/red_black_colors/red_black_colors.odin), if it terminates. A pred can also say what is [around a node](test/language/heap_nodes/red_black_colors/red_black_colors.odin), with an `exists` for the limits that nobody knows. A variable or a parameter can be a pointer to a pointer, like `^^Node` ([pointers_to_pointers](test/language/pointers_to_pointers/pointers_to_pointers.odin)), but not `&node.left`.

Without the tag a node can only be read. `free` of a tagged node isn't supported, and neither is `new` of one that has a slice in it. [heap_nodes](test/language/heap_nodes/) has more of this, and what is false about it is in [test/wrong](test/wrong/language/heap_nodes/).

The same model gives [a finite chain as a witness](test/toccata/list_removal/list_removal.odin), [a termination measure on cycles](test/toccata/schorr_waite/schorr_waite.odin), and the tagged `Expression :: union { … }` that three register allocators are proved over in [registers](test/toccata/registers/registers.odin).

## Floating point: what Odin does, and what is exact

A clause means what Odin does: `x + y` is rounded, `x == x` is wrong for a NaN. With `#Real` it is about the exact numbers instead. The code always goes on rounding. Only the clause changes, so both can be compared:

```odin
EPS :: 1.0 / (1 << 53)

/* @Verif
requires #Real(abs(x) <= 1e300 && abs(y) <= 1e300)
ensures #Real(abs(result - (x + y)) <= EPS * abs(x + y))
*/
add :: proc(x, y: f64) -> f64 { return x + y }
```

| In a clause | means |
| --- | --- |
| `result == x + y` | the same sum, rounded in the same way |
| `#Real(result == x + y)` | no error at all |
| `#Real(result == f64(x + y))` | the nearest float to the exact sum |
| `#Real(x < y) && result == x` | only what is in the brackets is exact |

Without brackets it can only stand at the beginning, and then the whole clause is exact: `requires #Real x >= 0`. It also says that every float in there is a number, not NaN and not infinite. In a `requires` that is assumed, in an `ensures` it has to be proved.

`@Verif @Real` is the same for a whole block. This is Sterbenz's theorem, and it is proved about the code that rounds:

```odin
/* @Verif @Real
requires y/2 <= x && x <= 2*y
ensures result == x - y
*/
sterbenz :: proc(x, y: f32) -> f32 { return x - y }

/* @Verif @Real
triangle :: lemma(x, y: f64) { ensures abs(x + y) <= abs(x) + abs(y) }
*/
```

Odin's `f16`, `f32` and `f64` round their results. `Real` is exact and exists only in specifications. Use `#Real` to express exact arithmetic on floating-point inputs.

`complex32`, `complex64` and `complex128` are two such floats, and they round. `Complex` is for them what `Real` is for the floats: exact, and only for clauses. Inside of `#Real` every complex number is exact:

```odin
// @Verif ensures result == a * b + 2i
with_literal :: proc(a, b: complex64) -> complex64 { return a * b + 2i }

// Dividing by 2 doesn't round here.
// @Verif requires #Real z == 6 - 8i
// @Verif ensures #Real result == z / 2 && abs(result) == abs(z) / 2
half :: proc(z: complex64) -> complex64 { return complex(real(z) / 2, imag(z) / 2) }

/* @Verif
size_squared :: lemma(z: Complex) { ensures z * conj(z) == abs(z) * abs(z) }
roots_of_one :: lemma(z: Complex) { ensures z * z == -1 ==> z == 1i || z == -1i }
*/
```

There is no option for any of this. 1prover first calculates with numbers and bounds for the rounding, which is fast. What that can't answer is tried with the bits, where NaN, infinities and signed zeros are what they are:

```odin
// @Verif requires fp_is_finite(x) && x != 0
// @Verif ensures result == 1
self_ratio :: proc(x: f64) -> f64 { return x / x }
```

If neither can rule out a NaN or an overflow then the result says so: `proved  if no float is NaN or infinite`. A `requires` with `#Real` or `fp_is_finite` takes the condition away. More examples are in [test/reals](test/reals/reals.odin), and what stays wrong is in [test/wrong/reals](test/wrong/reals/reals.odin).

## When a promise is broken

When an Odin run breaks a promise, the report shows the input and what the code did. For a closed logical claim, 1prover can also establish that its negation holds.

```odin
// @Verif ensures result >= x
double :: proc(x: int) -> int { return x * 2 }
```

```text
broken.odin:4: WRONG in double: the return breaks 'ensures result >= x'
      4 | double :: proc(x: int) -> int { return x * 2 }
  with x = -1, it returns -2
```

The caller also has to establish the callee's precondition. Here the return value matches the caller's promise, but the call itself violates `root`'s contract.

```odin
// @Verif requires x >= 0
// @Verif ensures result == x
root :: proc(x: int) -> int { return x }

// @Verif ensures result == -1
caller :: proc() -> int { return root(-1) }
```

```text
calls.odin:8: WRONG in caller: the call of root breaks its 'requires x >= 0'
      8 | caller :: proc() -> int { return root(-1) }
```

## A procedure that somebody gives you

`f` can be any procedure, and not everybody who calls you has contracts. So nothing is assumed about it that your clauses don't say. It can be nil, return something else each time and write to what it gets:

```odin
bump :: proc(a: []int) -> int { if len(a) > 0 do a[0] += 1; return 0 }

// @Verif requires f != nil && len(a) > 0
// @Verif ensures result == old(a[0])
first_after :: proc(f: proc(a: []int) -> int, a: []int) -> int {
	_ = f(a)
	return a[0]
}
```

For example, passing `bump` and `[0]` makes `first_after` return 1. Symbolic verification can report `NOT PROVED` at the call because `f` may write through its argument, even when the example generator misses this input.

With `requires is_pure(f)` it is proved. That says that `f` always returns, returns the same for the same arguments and changes nothing, and every caller has to show it: `first_after(bump, a)` is refused then. A clause that calls `f` says the same without a word more, and that there is one, because nothing else makes sense in a clause:

```odin
// @Verif ensures result == (x if f == nil else f(x))
apply_if :: proc(f: proc(x: int) -> int, x: int) -> int { return x if f == nil else f(x) }
```

In a lemma a `func` or a `pred` can be the argument, with a name or [without one](test/language/procedures/funcs_without_names/funcs_without_names.1prover), and it can use what is around it: `sum_to(func(k: Nat) -> Real { x * k }, n)`.

If your clauses say nothing and the body only calls `f`, then the proof has a condition, and `-strict` doesn't accept it: `if 'f' isn't nil` and `if 'f' ends and changes nothing`.

## Contracts for code that you don't want to change

A `.1prover` file repeats the package and the imports, and has a `contract` for each procedure. It has everything that comments have, plus `where` for the type parameters. What belongs to a loop is in `loop 1` or `loop name`, and what belongs before a statement is in `before "its code"`, or `before "its code" 2` for the second one with that code. `label` gives a point a name, so that `at(a, before)` is the slice as it was there. The labels of Odin are such names too. A procedure inside of another one is `outer.inner :: contract`. With `1prover a.1prover` only the contracts in that file are proved, and what they rely on. This is all that is said about `slice.sort_by`'s insertion sort, from [collections](collections/core/slice/insertion_sort.1prover):

```text
package slice

@(verify = "core:slice/hodgepodge_sort.odin")
hodgepodge_insertion_sort :: contract {
	where P == proc(i, j: E) -> bool, KIND == .Less
	requires is_strict_weak_order(call)
	ensures is_permutation(old(a), a)
	ensures is_sorted(a, call)

	loop 1 {
		invariant is_permutation(old(a), a)
		invariant forall x in 0..<i, y in x..<i :: !call(a[y], a[x])
	}

	loop 2 {
		invariant 0 <= j && j <= i
		invariant is_permutation(old(a), with_element(a, j, item))
		invariant forall x in 0..=i, y in x..=i :: x != j && y != j ==> !call(a[y], a[x])
		invariant forall y in j + 1..=i :: call(item, a[y])
	}

	before "a[j] = a[j-1]" { label before }

	before "j -= 1" { assert is_swapped(with_element(at(a, before), j, item), with_element(a, j - 1, item), j - 1, j) }
}
```

No line numbers and no hashes are in there. If the code changes, the contract still finds its loops and statements and is proved again. If a loop or a statement isn't there any more, or if several fit, that is an error, and never a clause that nobody looks at.

## Saying "trust me"

`trusted` accepts a clause without a proof and reports it as trusted, never as proved. It exists for bodies the verifier cannot execute, like these SIMD byte searches in Odin's `core:strings`:

```text
@(verify = "core:strings/strings.odin", code = "324316c4adfd1716")
index_byte :: contract {
	trusted
	ensures res == -1 || (0 <= res && res < len(s) && s[res] == c)
	ensures res >= 0 ==> forall i in 0..<res :: s[i] != c
	ensures res == -1 ==> forall i in 0..<len(s) :: s[i] != c
}
```

`code` is a hash of the body, and 1prover writes it. If Odin changes this procedure one day, the trust is gone until somebody has looked at it again. What relies on it says `trusting index_byte`, and with `-strict` that is a failure.

The [self-verification checks](1prover_formalisation/check.sh) name the trusted routines and check which proofs depend on them.

## The same language over Odin's library

[collections/](collections/) holds contracts for the `core:` and `base:` sources installed with Odin. Here is the contract for `core:bytes` prefix matching.

```text
@(verify = "core:bytes/bytes.odin")
has_prefix :: contract {
	ensures result == (len(s) >= len(prefix) && forall k in 0..<len(prefix) :: s[k] == prefix[k])
}
```

## Running it

Build with `make` or use `make release` for an optimized binary. The build needs Odin and Z3's static library at `z3/libz3.a`. The [Makefile](Makefile) searches common locations. To supply a different path, use `make release Z3_CANDIDATES=/path/to/libz3.a`.

Run `./1prover path` on an Odin file, a `.1prover` file or a directory. For example, `./1prover collections -only:hodgepodge_insertion_sort -show:results` checks the generic insertion sort against the installed library.

| Flag | Effect |
| --- | --- |
| `-show:results` | Print one row for every result. `-all` is the short form. |
| `-only:a,b` | only these |
| `-test` | only run the code with many inputs, and prove nothing |
| `-ask:"47: total == 0"` | is this always true before line 47? `YES`, `NO` with an input, or why nobody knows. It is `BLOCKED` if something before that line isn't proved |
| `-show:invariants` | what it found on its own. Also `checks`, `models` and `timings` |
| `-audit:mutations` | which small mistakes in the code would nobody notice? Also `requires`, `hints` and `strategies` that nobody needs |
| `-strict` | Fail the run on a trusted result or a proof with conditions. |
| `-cache:recheck` | prove everything again and begin with what worked. `refresh`, `off` and `read-only` do what they say |
| `-budget:3s`, `-timeout:5m`, `-jobs:4` | Limit search work per declaration, wall time for the proof phase and concurrent workers. |
| `-json` | the same results for a program: each row with its status, conditions and reason, each message with its place, clause and evidence |

`-help` has the usual ones, `-help:advanced` all of them with `-trace`, `-disable` and `-save-trace`. The older names of flags still work.

### Reading a result

| Result | What to check |
| --- | --- |
| `proved` | Read any conditions, such as `trusting f`, `if no float is NaN or infinite`, `if it terminates` or `with axioms`. |
| `trusted` or `supposed` | The statement was accepted as an assumption. Inspect its source. |
| `WRONG` or `WRONG CLAUSE` | Inspect the failing input or refutation. A broken invariant or assertion can leave the procedure's external promise intact. |
| `NOT PROVED` or `STOPPED` | The search left an obligation open. Check the stated goal and any budget limit. |
| `NOT VERIFIED` | Check the reported syntax, type or unsupported operation. |
| `BLOCKED` | Follow the named dependency to the proof that needs attention first. |

Exit code `0` means the run met the selected policy. For automation, inspect the JSON `proved` flag and each row's `status` and `conditions`. A run containing only trusted declarations can exit successfully without establishing a proof. Exit `1` indicates a failed check, input error or strict-mode rejection. Exit `2` means termination remains open in the default mode. A timeout returns `124` and an interrupt returns `130`.

Next to the proofs, `odin check` looks at every package that was asked for, because 1prover itself only reads what some clause needs. A package that Odin doesn't accept is reported as `DOESN'T COMPILE`, with the compiler's own messages, and the exit code is 1. As in Odin, a file with a `#+build` tag or a name like `x_windows.odin` for another system is left out, unless it is named on the command line. `#config` has its default value, and `when` takes the branch of this system.

## Language coverage and limits

The [language examples](test/language/) show the supported operations. Coverage varies by operation, especially when pointers or mutable storage cross a call.

| Area | Examples in the repository |
| --- | --- |
| Types and names | [Imported constants](test/language/other_packages/other_packages.odin), [second names like `size :: length`](test/language/other_names/other_names.odin), [`typeid`, `min(T)` and `where`](test/language/generic/type_parameters.odin) |
| Tables | [What an element of a constant table can be](test/language/tables/tables.odin), [permutations of a part](test/language/parts_in_order/parts_in_order.odin) |
| Storage and layout | [Anonymous unions, `#raw_union` and `bit_field`](test/language/memory/memory.odin), [updates through record fields](test/language/places/) |
| Numbers and text | [`f16`, matrices and `cstring`](test/language/types/types.odin), [complex numbers](test/complex/complex.odin), [counters with a size](test/language/sized_loops/sized_loops.odin) |
| Calls and mutation | [Procedure values and purity](test/language/procedures/), [groups with defaults](test/language/procedures/group_defaults/group_defaults.odin), [calls in arguments](test/language/procedures/inner_calls/inner_calls.odin), [package variables](test/language/package_variables/), [procedures that never return](test/language/never_returning/never_returning.odin), [shared heap nodes](test/language/heap_nodes/), [negative controls](test/wrong/language/) |
| Definitions | [`$T`, `$N`, `where` and groups for preds, funcs and lemmas](test/language/typed_definitions/typed_definitions.odin), [contracts and lemmas in a file of their own](test/language/sidecars/code.1prover) |

Known gaps include `any`, `&node.left` as a pointer to a link, and contracts for procedures that return a part of their parameter. The native example generator also has limited coverage of aliases. See [open tasks](TASKS.md) for reproductions and outstanding proof obligations.

## Where the rest of the examples are

```text
test/logicgallery/         propositions: sets, quantifiers, induction
test/toccata/              the Why3 gallery, ported proof for proof
test/advent/               a month of small programs with contracts
test/why3/                 sorting, lists, trees, with permutation proofs
test/boldo/                programs with floats and their rounding errors
test/collections/          small copies of procedures from core:
test/wrong/                claims that are false, and may not be proved
collections/               contracts for Odin's core: and base: sources
1prover_formalisation/     the verifier's own contracts
checks/                    tests of the verifier itself
tree-sitter/               colors for .1prover files and @Verif comments
HISTORY/                   what was tried, and what didn't work
```

## Checking the verifier

The [saved suite report](test/STATUS.md) records the tested binary, limits, proof conditions and per-directory results. It is a snapshot. Run `make verdicts` to refresh it for your checkout.

| Command | What it checks |
| --- | --- |
| `make units` | Odin unit tests for the verifier and the native runner |
| `make checks` | [Regression suites](checks/run.py), including comparisons against native Odin |
| `make wrong` | Deliberately false claims in [test/wrong](test/wrong/) |
| `make self` | [Selected contracts for 1prover's own source](1prover_formalisation/) |

## Provenance

Personal research project. Odin, Z3, Why3, the Toccata gallery and Odin's `core:` library keep their own licenses and provenance. If you find a false proof, preserve the smallest reproducer before fixing it — that is the most valuable contribution this project can receive.
