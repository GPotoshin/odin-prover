package five_colors

import "core:fmt"
import "core:math/rand"
import "core:slice"

// Random drawings are taken apart, to see that the regions are what is meant. Every side has to be in there once, and is_region has to be true.

// The third corner of the triangle that is on the left of a side
Drawing :: map[[2]int]int
Sides   :: map[[2]int]bool

add_triangle :: proc(drawing: ^Drawing, a, b, c: int) { drawing[{a, b}], drawing[{b, c}], drawing[{c, a}] = c, a, b }

side_of :: proc(a, b: int) -> [2]int { return {min(a, b), max(a, b)} }

// Each new corner is outside of what is there, and sees some neighbors on the border. Then sides inside are exchanged for the other diagonal.
random_drawing :: proc(n, changes: int) -> (drawing: Drawing, border: [dynamic]int) {
	append(&border, 0, 1)
	for v in 2..<n {
		i := rand.int_max(len(border) - 1)
		j := i + 1
		if rand.int_max(2) == 0 do j += rand.int_max(len(border) - j)
		for k in i..<j do add_triangle(&drawing, border[k], v, border[k + 1])
		if j > i + 1 do remove_range(&border, i + 1, j)
		inject_at(&border, i + 1, v)
	}
	for _ in 0..<changes {
		i := rand.int_max(len(drawing))
		a, b, c: int
		for side, third in drawing {
			if i == 0 do a, b, c = side[0], side[1], third
			i -= 1
		}
		d, is_inside := drawing[{b, a}]
		if !is_inside || ([2]int{c, d}) in drawing || ([2]int{d, c}) in drawing || side_of(c, d) == side_of(border[0], border[len(border) - 1]) do continue
		delete_key(&drawing, [2]int{a, b})
		delete_key(&drawing, [2]int{b, a})
		add_triangle(&drawing, a, d, c)
		add_triangle(&drawing, d, b, c)
	}
	return
}

// 'border' goes from the corner after p to q
region_of :: proc(drawing: Drawing, p: int, border: []int) -> ^Region {
	if len(border) == 1 do return nil
	r := new_clone(Region{corner = border[0]})
	behind: [dynamic]int
	end := &r.spokes
	u := p
	for {
		is_there: bool
		u, is_there = drawing[{u, r.corner}]
		assert(is_there)
		append(&behind, u)
		if i, is_last := slice.linear_search(border, u); is_last {
			append(&behind, ..border[i + 1:])
			r.last = u
			r.behind = region_of(drawing, p, behind[:])
			r.beside = region_of(drawing, r.corner, border[1:i + 1])
			return r
		}
		end^ = new_clone(Corners{first = u})
		end = &end^.rest
	}
}

// is_region for real. Returns the border and all corners.
take_apart :: proc(r: ^Region, p, q: int, sides: ^Sides) -> (border: []int, corners: map[int]bool) {
	found :: proc(sides: ^Sides, a, b: int) {
		assert(side_of(a, b) not_in sides)
		sides[side_of(a, b)] = true
	}
	if r == nil {
		assert(p != q)
		found(sides, p, q)
		corners[p], corners[q] = true, true
		return slice.clone([]int{q}), corners
	}
	behind, others := take_apart(r.behind, p, q, sides)
	border, corners = take_apart(r.beside, r.corner, r.last, sides)
	assert(r.corner not_in others)
	for x in others {
		assert(x not_in corners || x == r.last)
		corners[x] = true
	}
	found(sides, p, r.corner)
	i := 0
	for u := r.spokes; u != nil; u = u.rest {
		assert(behind[i] == u.first)
		found(sides, r.corner, u.first)
		i += 1
	}
	assert(behind[i] == r.last)
	return slice.concatenate([][]int{{r.corner}, border, behind[i + 1:]}), corners
}

main :: proc() {
	context.allocator = context.temp_allocator
	inside, most: int
	for round in 0..<ROUNDS {
		n := 3 + round % 40
		drawing, border := random_drawing(n, 3 * n if round % 2 == 0 else 0)
		p, q := border[0], border[len(border) - 1]
		r := region_of(drawing, p, border[1:])

		sides: Sides
		found_border, corners := take_apart(r, p, q, &sides)
		assert(slice.equal(found_border, border[1:]) && len(corners) == n)
		count: int
		for side in drawing {
			assert(side_of(side[0], side[1]) in sides)
			if side[0] < side[1] || ([2]int{side[1], side[0]}) not_in drawing do count += 1
		}
		assert(len(sides) == count)

		colors := five_colors(r, p, q, n)
		degrees := make([]int, n)
		for side in sides {
			assert(colors[side[0]] != colors[side[1]])
			degrees[side[0]] += 1
			degrees[side[1]] += 1
		}
		inside += n - len(border)
		most = max(most, slice.max(degrees))
		free_all(context.temp_allocator)
	}
	fmt.println(ROUNDS, "drawings,", inside, "corners inside, at most", most, "sides at one corner")
}

ROUNDS :: #config(ROUNDS, 2000)
