# Seven squares in a 2 × 3 rectangle: branch and bound (floating point, not a proof)

`solver.cpp` bounds the total of n squares with any tilts in a 1 × x rectangle. It branches on the order of the squares on both axes, on the direction and size of the tilts and on the conditions of linear inequalities for pairs and triples of squares. Most of these inequalities come from [stanley-rectangle](https://github.com/RO-BURa/stanley-rectangle) (Section 7A of its `PROOF.md`), the others are described below.

```
g++ -O3 -march=native -o solver solver.cpp
./solver 7 3/2 3 1 20000000000 1 6 400 3 .02 0 1 1 0 2     # first half, about two hours
./solver 7 3/2 3 1 20000000000 1 6 400 3 .02 0 1 1 1 2     # second half, a bit more than one hour
```

Result: both halves end, with 34.6 million closed branches and none left open. So total ≤ 6 for seven squares in a 2 × 3 rectangle, **up to the rounding errors and a tolerance of 10⁻⁷ in the linear programs**. To become a proof it needs exact arithmetic, above all in the branches where the bound is exactly 6, and a written proof of every inequality.

**Six and seven squares in the unit square.** With `GS` one gives upper bounds for fewer squares in the same rectangle:

```
GS=1,1,1.5,2,2 ./solver 6 1 7/3 1 90000000 1 6 400 3 .02 0 1 1              # about a second: six squares have total at most 7/3
GS=1,1,1.5,2,2,2.33334 ./solver 7 1 2.501 1 90000000 1 6 400 3 .02 0 1 1    # about two minutes: seven squares have total at most 2.501
```

Both end with no open branch, again in floating point only. For eight squares and 8/3 the run was stopped after half an hour without an open branch, but it was far from finished. For ten squares the same method would need at least some 10¹⁰ linear programs by a rough estimate, probably many more. That is out of reach here.

**The inequality with the direction of the tilt.** Let A be before B on the x-axis, and let A° be the upright square inside A with the same centre. A point on its right side is not in B and is left of the centre of B. If B has side s and tilt t, 0 ≤ t ≤ 45°, its left boundary at the height o above the centre is s/(2cos t) + o·tan t to the left of the centre, for −(c + m)s/2 ≤ o ≤ (c − m)s/2, with c = cos t, m = sin t. Here o counts upwards for a counterclockwise tilt and downwards for a clockwise one. So the right side of A° is at least that far from the centre of B, for every o that it covers in this range.

`lemma_test.c` tries to violate the new inequalities with pairs of real squares.
