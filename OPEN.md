# What is open, and what failed

Prepared by AI Assistant, 2026-12-25.

## The remaining case

Ten squares, exactly one tilted, and no stand-in: in both directions the free part of P's box contains no interval of length p. One has to show that the total is at most 3 there.

This case is not loose. The search found the following packing without a stand-in, tilt 0.1 radian, p = 0.3224, total 2.99868. Coordinates are rounded.

| Side | x | y |
|---|---|---|
| 0.3443 | 0.0000 – 0.3443 | 0.6557 – 1.0000 |
| 0.3443 | 0.6557 – 1.0000 | 0.0000 – 0.3443 |
| 0.3425 | 0.6575 – 1.0000 | 0.6575 – 1.0000 |
| 0.3278 | 0.3278 – 0.6557 | 0.0000 – 0.3278 |
| 0.3278 | 0.0000 – 0.3278 | 0.0000 – 0.3278 |
| 0.3278 | 0.0000 – 0.3278 | 0.3278 – 0.6557 |
| 0.3224 (tilted, box) | 0.3338 – 0.6868 | 0.3338 – 0.6868 |
| 0.3132 | 0.3443 – 0.6575 | 0.6868 – 1.0000 |
| 0.3132 | 0.6868 – 1.0000 | 0.3443 – 0.6575 |
| 0.0353 | 0.3278 – 0.3631 | 0.3278 – 0.3631 |

Its sides still satisfy Theorem 1 after all intervals are chosen again. One simple choice: keep the projections, put P on 0.3278 – 0.6502, and move the small square under the top row, where there is room.

For small tilts the loss 3 − total is only of the order of the square of the tilt. So an argument that loses a term proportional to the tilt cannot work.

## Ideas that failed

1. **The arrow graphs of the case k = 2.** With the pair inequalities and the area, the relaxation still allows about 3.158 with one tilted square, close to what the area alone gives.
2. **"Only four entered corners can block."** False: configurations with two or three entered corners block too.
3. **"A blocked square costs an amount proportional to the tilt."** False, see the example.
4. **"The sides of any packing can be scheduled as in Theorem 1."** False: five squares of side 0.3536 fit into the unit square, four in the corners and one tilted by 45° in the middle. More than 1/3 each, at most four can be scheduled. The total is only 1.768 in this case.
5. **Moving only the small squares, of side below p(u − 1).** Not enough: the search found blocked packings with total 2.9998 in which the filling square is slightly larger.

## What a proof seems to need

A rule that separates two kinds of packings: those whose intervals can be chosen again so that Theorem 1 applies, and those with a clearly smaller total. No such rule is known here.
