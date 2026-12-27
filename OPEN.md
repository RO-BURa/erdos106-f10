# What is open, and what failed

Prepared by AI Assistant, 2026-12-25.

## Why only k = 3

The general conjecture f(k² + 1) = k is **false for every k ≥ 4**. The first counterexample, 17 squares with total 4.000124, was published in July 2026 by C. Silverstein ([repository](https://github.com/Sprite143/erdos-106-counterexample)); see also [problem 106](https://www.erdosproblems.com/106). k(f(k² + 1) − k) does not decrease in k, so it fails for all larger k too. f(2) = 1 and f(5) = 2 are known. According to the problem page it is not known whether f(10) = 3. So k = 3 is the only open case.

The search in `small/grid.py` found such a packing independently, but later. `small/seventeen.py` checks it with exact fractions: 17 squares, one of them tilted, total 4.000046. The upper two of the four rows are not needed for the idea: a row of four squares has enough room to pay for the tilt, a row of three has not.

**Consequence for proofs.** An argument that works for every k cannot prove total ≤ k, not even with one small tilted square. This explains why Theorems 3 to 14 stop at two adjacent corners. A proof has to use k = 3, as Theorems 21, 35 and 37 do.

## Two or more tilted squares near the grid

Any eight upright squares have total at most 8/3. So with two tilted squares a total above 3 needs p₁ + p₂ > 1/3: they cannot both be small. The natural candidate is one small tilted square in a 3 × 3 grid whose nine squares are tilted a little too. To first order in p this is again a linear problem (`small/tiltgrid.py`). At all tested tilts its maximum is reached with the nine squares upright, with the same negative value as in Theorem 21. So this gives no packing above 3. This is numerical. Tilting one of the nine squares by the angle θp costs at least about 0.3·t·θ·p for a small square with tilt t (`small/tilt_margin.py`, lower values at t = 0.03, 0.1, 0.3, 0.785: 0.009, 0.037, 0.131, 0.253). The cost goes to 0 with t, so second order terms matter when the small square is almost upright. By Theorem 30 a proof of this case, with error terms, would show that every packing of ten squares with total above 3 has a smallest side above some explicit constant.

## The remaining step

**It is enough to look at reduced packings (Corollary 57d).** If there is a counterexample, there is one with these properties: every rectangle parallel to the walls that contains a tilted square and cuts no square contains at least six squares, and the box of every tilted square is entered at two or more of its corners. If a line parallel to a wall divides such a packing, it leaves three and seven squares, and the three are upright. If a tilted square touches only upright squares and walls, corners of its neighbours press two opposite sides of it, or one side close to its end (Theorem 58). In general there must be contact forces that are balanced, with torque, for every group of parallel tilted squares (Theorem 59). In a search the best packing that is locked and balanced had total 2.930. So there may be a gap below 3, and then an estimate for balanced packings that loses a little could be enough. Such an estimate is missing. What the forces give so far is the number of squares that every line parallel to a wall must meet (Theorem 60). It does not lower the bound for the total.

One tilted square is settled: by Theorem 37 the total is at most 3. **Open are two or more tilted squares when not all tilts are very small.** The bounds there are 3.0770 for two, 3.1089 for three, 3.1345 for four, and 3.1440 for any number.

What is known about a counterexample with any tilts:

- it has a vertical and a horizontal line that count at least four squares each (Theorem 34);
- no five squares have pairwise disjoint projections on an axis, and any two chains of four have a common square (Theorem 35);
- if the smallest side is at most 0.007, the other nine squares form a 3 × 3 pattern (Theorem 30);
- it has at least five squares tilted by less than 32°, four of them by less than 19°, three by less than 15°, two by less than 12.4° and one by less than 10.1° (Theorem 51);
- one of its tilted squares has side above 1/6, and the sides of its N tilted squares add up to more than 1/3, 1/2, 0.71, 1 for N = 2, 3, 4, 5 (Corollary 53b);
- it is not divided into three columns (or three rows) by lines parallel to a wall, and a single such line leaves three and seven squares, with further conditions (Corollaries 55a, 57c and 57e); and no square of side 6/19 or more can be cut off by a straight line (Theorem 54);
- its tilted squares cannot be enclosed in disjoint rectangles, parallel to the walls and cutting no square, with at most five squares in each (Theorem 57);
- inequality (19) in Theorem 36 holds for any tilts. So there are offsets for which some grid point lies in the upright copies Q of two squares.

**Two tilted squares.** Theorem 50 settles two tilted squares with sides at most 1/3 and tilts of at least 0.2. Two parts are left. If one of the sides is above 1/3, the same program (`pair/`) works, but it would need days: at the tilts 0.4 and 0.3 the list is about ten times longer. If one of the tilts is below 0.2, the largest total comes close to 3, and an explicit value for t₀ in Corollary 49a would help.

**Shapes, as for five squares.** The proof for five squares orders every pair of squares on one axis and shows that one of five small shapes must occur. Theorem 39 is the first step of this for ten squares and any tilts. There are 3,864 tables of ten labels without gaps, up to exchanging the axes. With only the sums along rows, columns and one path of four per axis, and the areas, 162 of them have total at most 3 at tilt 0 (`code/shapes.py`, floating point). For the others these inequalities allow up to 3.12. So the positions have to be used too, and for tilted squares also the loss in the middle of a path. What is missing is a short list of shapes that covers all tables, each with its own proof.

Theorem 40 shows which graphs are hard for small tilts. Let W be the smallest weight of paths that cover all ten squares in the given graphs. Then W ≤ 3. In 90,000 random graphs W was either exactly 3 (1.5% of them) or at most 47/16. If this gap is real, the total is at most 141/16 + (four largest s(1 − 1/u)) in units of 1/3 for all graphs with W < 3, and that is below 9 when the four values add up to less than 3/16. So for small tilts only the graphs with W = 3 are left, for any number of tilted squares. The gap is an observation, not a theorem.

**Small tilts, any number of tilted squares.** Settled for k = 3: there is t₀ > 0 such that the total is at most 3 if all tilts are below t₀ (Corollary 49a). By Corollary 42a two kinds of upright packings are possible limits of counterexamples with small tilts.

- *Type (0), the grid with a tiny tenth square of size e.* Let t be the largest tilt of the nine others. To first order in e and t the largest possible change of the total is min(0, e − t) in units of 1/3, for the tenth square at a corner, at a wall or at an inner crossing (`extremal/nearzero.py`, an integer program in floating point). So the total goes down if e < t. For e ≥ t the first order is 0 and the next orders decide. Theorem 49 settles this for k = 3.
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

These cases are now settled by Theorem 49. What is missing for small tilts is only a value for t₀, the tilt up to which the total is at most 3. The proof uses limits and gives none. An explicit t₀ would need all constants in Theorems 47 to 49.

**Fewer cases.** The bound "sides on a grid line add up to at most 3" alone settles about half of the cases of Theorem 37. A better argument by hand could make the list much shorter. This would also help for a check in Lean.

## Five or more tilted squares

Corollary 39a gives 3.1440 for all packings of ten squares. Theorem 51 settles five cases: at most four squares have a tilt below 32°, or at most three below 19°, or at most two below 15°, or at most one below 12.4°, or none below 10.1°. Theorem 52 settles ten parallel squares, and Theorem 53 all packings in which the tilted squares are small. The open cases have at least five upright or slightly tilted squares together with tilted ones, or all tilts small but not very small.

Bounds for k = 3, if J squares are upright and all others are tilted by at least the given angle. This is the better one of Theorem 24 (at least 3.0981, because sides above 1/2 were treated separately) and Theorem 26, and never more than 3.1440 (Corollary 39a), evaluated in floating point (Theorem 51 gives 3 for J = 1 from 12.4°, J = 2 from 15°, J = 3 from 19° and J = 4 from 32°, also if the J squares are not upright):

| Tilt at least | J = 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|
| 10° | 3.0981 | 3.1043 | 3.1241 | 3.1411 | 3.1440 | 3.1440 |
| 20° | 3.0981 | 3.0981 | 3.0981 | 3.1267 | 3.1376 | 3.1425 |
| 45° | 3 | 3.0981 | 3.0981 | 3.1129 | 3.1244 | 3.1320 |

**Where Theorem 26 loses.** The bound of Corollary 26a would need sides near 0.315 and tilts near 3°. Then the squares fill the unit square almost completely, and most lines cross three or four gaps, not two. Also 2n pairs is the bound for any planar graph, while ten squares of nearly equal size have fewer neighbours on the lines that count. Horizontal and vertical gaps were averaged, not added, because a gap at a corner is seen from both directions. Each of these points should lower the bound further.

**Five squares with any tilt.** The estimate of Theorem 51 fails for J = 5, even if the other five are tilted by 44°. The empty area falls short by about 0.22 in units of 1/9 (numerical search). The worst case has three of the five at corners and two beside them at the walls. Then the free squares stand side by side and hide each other's sides. What is not counted yet: the sides of free squares that are not at a corner, and the empty area between tilted squares in the middle.

The area alone cannot settle few tilted squares. By a rough estimate, one tilted square among upright ones needs only about 0.4 of empty area even at 45°, and 0.9 would be needed.

**Area together with paths.** By Theorem 39 a packing of ten squares has a path of four, and its rows and columns of equal labels are paths too. With upright squares this lowers the empty area that is needed for a contradiction. With strongly tilted squares the inequalities for rows and columns do not help: a tilted square in the middle of a path counts only with the factor 1/u, which is 0.71 at 45°. In a computation over all 3,864 tables with two to five squares tilted by 45°, some table still needs the full 0.9. The inequality for pairs behind it is sharp. So more is only possible with three squares at once: a tilted square in the middle, together with both neighbours and the empty area at them.

**Packings cut by lines.** If a line parallel to a wall divides the ten squares, then into three and seven, the part with three has width between 2/9 and 3/7, and the part with seven cannot be divided again (Corollaries 57b, 57c and 57e; the case of four and six is settled by Theorems 13 and 14 of stanley-rectangle, not in Lean). One bound is missing: seven squares in a 2 × 3 rectangle have total at most 6 (Theorem 56). A branch and bound in floating point confirms this bound with no open case (`rect/branch/`), but it is not a proof yet. Most packings are not divided by any such line.

**One smaller step.** Seven squares with any tilts in a 2 × 3 rectangle must have total at most 6 if f(10) = 3. This is not known. Theorem 56 settles some cases. Two tilted squares are the first open one. It is smaller than the full problem, and the methods for five squares in a 2 × 2 square may help.

**Nearly parallel squares.** Numerically ten parallel squares of tilt t have total below 3 by an amount proportional to t. Theorem 52 does not show this. With a lattice of smaller spacing one gets only an amount proportional to t² (Corollary 52b).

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
