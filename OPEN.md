# What is open, and what failed

Prepared by AI Assistant, 2026-12-25.

## Why only k = 3

The general conjecture f(k² + 1) = k is **false for every k ≥ 4**. The first counterexample, 17 squares with total 4.000124, was published in July 2026 by C. Silverstein ([repository](https://github.com/Sprite143/erdos-106-counterexample)); see also [problem 106](https://www.erdosproblems.com/106). k(f(k² + 1) − k) does not decrease in k, so it fails for all larger k too. f(2) = 1 and f(5) = 2 are known. According to the problem page it is not known whether f(10) = 3. So k = 3 is the only open case.

The search in `small/grid.py` found such a packing independently, but later. `small/seventeen.py` checks it with exact fractions: 17 squares, one of them tilted, total 4.000046. The upper two of the four rows are not needed for the idea: a row of four squares has enough room to pay for the tilt, a row of three has not.

**Consequence for proofs.** An argument that works for every k cannot prove total ≤ k, not even with one small tilted square. This explains why Theorems 3 to 14 stop at two adjacent corners. A proof has to use k = 3, as Theorems 21, 35 and 37 do.

## Two or more tilted squares near the grid

Any eight upright squares have total at most 8/3. So with two tilted squares a total above 3 needs p₁ + p₂ > 1/3: they cannot both be small. The natural candidate is one small tilted square in a 3 × 3 grid whose nine squares are tilted a little too. To first order in p this is again a linear problem (`small/tiltgrid.py`). At all tested tilts its maximum is reached with the nine squares upright, with the same negative value as in Theorem 21. So this gives no packing above 3. This is numerical. Tilting one of the nine squares by the angle θp costs at least about 0.3·t·θ·p for a small square with tilt t (`small/tilt_margin.py`, lower values at t = 0.03, 0.1, 0.3, 0.785: 0.009, 0.037, 0.131, 0.253). The cost goes to 0 with t, so second order terms matter when the small square is almost upright. By Theorem 30 a proof of this case, with error terms, would show that every packing of ten squares with total above 3 has a smallest side above some explicit constant.

## The remaining step

One tilted square is settled: by Theorem 37 the total is at most 3. **Open are two or more tilted squares.** The bounds there are 3.0770 for two, 3.1089 for three, 3.1345 for four, and 3.1516 for any number.

What is known about a counterexample with any tilts:

- it has a vertical and a horizontal line that count at least four squares each (Theorem 34);
- no five squares have pairwise disjoint projections on an axis, and any two chains of four have a common square (Theorem 35);
- if the smallest side is at most 0.007, the other nine squares form a 3 × 3 pattern (Theorem 30);
- inequality (19) in Theorem 36 holds for any tilts. So there are offsets for which some grid point lies in the upright copies Q of two squares.

**Two tilted squares.** The list of cases of Theorem 37 can be made in the same way, with two copies Q. For fixed tilts all conditions are still linear, also the separation of the two tilted squares. But there are two tilts instead of one, so the check needs polynomials in two variables on rectangles, and the cases near the 3 × 3 table, which Theorem 21 settles for one tilted square with exact fractions, need a new treatment. A test with fixed tilts (0.4 and 0.3) found no packing above 3 in the part that was finished, but one pair of tilts would take several hours, and a proof needs all pairs. Asking only for a bound a little above 3, or adding the area, hardly makes it faster. So the list has to be shortened by hand first.

**Shapes, as for five squares.** The proof for five squares orders every pair of squares on one axis and shows that one of five small shapes must occur. Theorem 39 is the first step of this for ten squares and any tilts. There are 3,864 tables of ten labels without gaps, up to exchanging the axes. With only the sums along rows, columns and one path of four per axis, and the areas, 162 of them have total at most 3 at tilt 0 (`code/shapes.py`, floating point). For the others these inequalities allow up to 3.12. So the positions have to be used too, and for tilted squares also the loss in the middle of a path. What is missing is a short list of shapes that covers all tables, each with its own proof.

Theorem 40 shows which graphs are hard for small tilts. Let W be the smallest weight of paths that cover all ten squares in the given graphs. Then W ≤ 3. In 90,000 random graphs W was either exactly 3 (1.5% of them) or at most 47/16. If this gap is real, the total is at most 141/16 + (four largest s(u − 1)) in units of 1/3 for all graphs with W < 3, and that is below 9 when the four values add up to less than 3/16. So for small tilts only the graphs with W = 3 are left, for any number of tilted squares. The gap is an observation, not a theorem.

**Small tilts, any number of tilted squares.** By Corollary 42a two kinds of upright packings are left as possible limits of counterexamples with small tilts.

- *Type (0), the grid with a tiny tenth square of size e.* Let t be the largest tilt of the nine others. To first order in e and t the largest possible change of the total is min(0, e − t) in units of 1/3, for the tenth square at a corner, at a wall or at an inner crossing (`extremal/nearzero.py`, an integer program in floating point). So the total goes down if e < t. For e ≥ t the first order is 0 and the next orders decide.
- *Type (B).* Settled for k = 3 by Theorem 48: no counterexample is close to one of these packings.

**Where k = 3 and k = 4 differ.** Take type (0) again, let τ be the tilt of the tiny square, and measure everything in units of its size e. To first order this is a linear problem with choices, also when the nine (or sixteen) other squares may tilt (`extremal/nearzero_tilted.py`, floating point). The largest change of the total, divided by e:

| τ (radian) | k = 3, corner or wall | k = 3, inner crossing | k = 4, inner crossing (1, 1) or (2, 1) |
|---|---|---|---|
| 0.05 | −0.00113 | −0.00010 | **+0.00029** |
| 0.15 | −0.00839 | −0.00212 | **+0.00092** |
| 0.30 | −0.02515 | −0.01265 | −0.00256 |
| 0.50 | −0.04696 | −0.04132 | −0.01871 |
| π/4 | −0.06066 | −0.06066 | −0.06066 |

So for k = 4 a tiny square with a small tilt at an inner crossing gives a total above k, and for k = 3 it does not. The best tilt of all other squares was 0 in every case, so tilting them did not help. The same with exact trigonometry (`extremal/exact_near_grid.py`): for e = 0.03, 0.1, 0.2 and τ = 0.03, 0.08, 0.15, 0.3 the total is below 3 in all 36 cases for k = 3, and it is above 4 for k = 4 when τ ≤ 0.15. In no case did a search over the tilts of the other squares improve the total. This test finds the counterexamples for k = 4, so it is better evidence than the random searches. For k = 3 the first-order statement is now proved for every τ > 0 (Theorem 44).

What is missing:

- type (0) with τ → 0. Theorem 44 settles all places for k = 3 when the tilt τ of the tiny square stays away from 0. For τ → 0 the margin at an inner crossing is only of the order τ³. Also, the size e of the tiny square can be about as large as the tilt t of a neighbour, and the first-order change is 0. A search with exact trigonometry (`extremal/wedge.py`, e = 0.04, t between 0.6e and 1.1e at the start) found that the total always goes down there, by at least about 0.1e² (units of 1/3), for k = 2 and 3;

**Fewer cases.** The bound "sides on a grid line add up to at most 3" alone settles about half of the cases of Theorem 37. A better argument by hand could make the list much shorter. This would also help for a check in Lean.

## Five or more tilted squares

Corollary 26b gives 3.1516 for all packings of ten squares. Theorem 25 settles the case that all squares are tilted by at least 16.9° against the walls. The open cases mix upright or nearly upright squares with tilted ones.

Bounds for k = 3, if J squares are upright and all others are tilted by at least the given angle. This is the better one of Theorem 24 (at least 3.0981, because sides above 1/2 were treated separately) and Theorem 26, evaluated in floating point:

| Tilt at least | J = 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|
| 10° | 3.0981 | 3.1043 | 3.1241 | 3.1411 | 3.1490 | 3.1516 |
| 20° | 3.0981 | 3.0981 | 3.0981 | 3.1267 | 3.1376 | 3.1425 |
| 45° | 3 | 3.0981 | 3.0981 | 3.1129 | 3.1244 | 3.1320 |

**Where Theorem 26 loses.** The bound of Corollary 26a would need sides near 0.315 and tilts near 3°. Then the squares fill the unit square almost completely, and most lines cross three or four gaps, not two. Also 2n pairs is the bound for any planar graph, while ten squares of nearly equal size have fewer neighbours on the lines that count. Horizontal and vertical gaps were averaged, not added, because a gap at a corner is seen from both directions. Each of these points should lower the bound further.

## A packing with one tilted square and total close to 3

Tilt 0.035 radian, total 2.99980, rounded coordinates. It has no stand-in, and its sides cannot be scheduled as in Theorem 1 in any way.

| Side | x | y |
|---|---|---|
| 0.3372 | 0.6628 – 1.0000 | 0.6628 – 1.0000 |
| 0.3371 | 0.0000 – 0.3371 | 0.0000 – 0.3371 |
| 0.3371 | 0.6629 – 1.0000 | 0.0000 – 0.3371 |
| 0.3316 | 0.0000 – 0.3316 | 0.6684 – 1.0000 |
| 0.3315 (tilted, box) | 0.3313 – 0.6743 | 0.3258 – 0.6688 |
| 0.3313 | 0.0000 – 0.3313 | 0.3371 – 0.6684 |
| 0.3312 | 0.3316 – 0.6628 | 0.6688 – 1.0000 |
| 0.3258 | 0.3371 – 0.6629 | 0.0000 – 0.3258 |
| 0.3257 | 0.6743 – 1.0000 | 0.3371 – 0.6628 |
| 0.0113 | 0.3316 – 0.3429 | 0.6575 – 0.6688 |

The middle row leaves 1 − 0.3313 − 0.3257 = 0.3430 for P and the small square, which need 0.3428.

For small tilts the loss 3 − total is only of the order of the square of the tilt. So an argument that loses a term proportional to the tilt cannot work.

## Ideas that failed

1. **The arrow graphs of the case k = 2.** With the pair inequalities and the area, the relaxation still allows about 3.158 with one tilted square, close to what the area alone gives.
2. **"Only four entered corners can block."** False: configurations with two or three entered corners block too.
3. **"A blocked square costs an amount proportional to the tilt."** False, see the example above.
4. **"The sides of any packing can be scheduled as in Theorem 1."** False: five squares of side 0.3536 fit into the unit square, four in the corners and one tilted by 45° in the middle. More than 1/3 each, at most four can be scheduled. The total is only 1.768 in this case.
5. **Moving a few squares.** Moving up to three upright squares to new intervals gives the condition of Theorem 1 in 872 of the 1,389 packings, but not in the packing above.
6. **"Five squares in a W × H rectangle have total at most W + H."** False: for 1.05 × 1 the search finds 2.10.
7. **"The sides always split into k groups of sum at most 1."** False with a tilted square: five squares of side 0.3536, see 4. For upright squares the search found no counterexample.
