# What is open, and what failed

Prepared by AI Assistant, 2026-12-25.

## The remaining step

Ten squares, exactly one tilted. Show that Theorem 3 or Theorem 7 applies, or that the total is at most 3 for another reason.

A search collected 13,182 packings without a stand-in. For 1,389 of them, the 700 with the largest totals and random others, the hypothesis of Theorem 7 was tested directly:

| Total at least | Tested | Theorem 7 does not apply |
|---|---|---|
| 2.90 | 946 | 3 |
| 2.95 | 881 | 2 |
| 2.99 | 739 | 0 |
| 2.999 | 186 | 0 |

In all, it applies to 1,382 of 1,389. The largest total among the other seven is 2.95985. This is evidence from floating point searches, not a proof.

By Theorem 9 only packings are left in which squares enter P's box at two adjacent corners or at three or four corners, or more than two squares enter at two opposite corners.

Two things are missing.

1. **The rows.** If the k² − 1 other upright squares have sides above 1/(k + 1), no line meets more than k of them, so they split into k rows. The row with room for P and e has to be found. For small squares there is no argument yet.
2. **Large intrusions and other places for e.** Lemma 8 covers small intrusions and e in a corner of P's gap.

A second search looked at packings without a stand-in, with total at least 2.9 and eight squares above 1/4. Here e is the smallest square, and "room" means that a gap around P has length at least p + e.

| Intrusion into P's box | Room | No room |
|---|---|---|
| at most p(u − 1)²/2 at every side | 2,859 | 9 |
| larger | 72 | 191 |

So nearly all open cases have a large intrusion. The largest total found without room is 2.98969, with e far away from P.

**Two entering squares at adjacent corners, no stand-in.** Largest totals found for ten squares, by a directed search:

| Tilt (rad) | p ≥ 0.03 | p ≥ 0.2 |
|---|---|---|
| 0.1 | 2.9975 | 2.9965 |
| 0.3 | 2.9934 | 2.9834 |
| 0.7 | 2.9881 | 2.9737 |

Here the loss is about proportional to the tilt, while the excess that Theorem 11 leaves is quadratic. So this case should be within reach. What is missing is a lower bound for the loss.

**Theorem 13.** Its hypotheses were tested on 4,000 packings without a stand-in: the 1,500 with the largest totals and 2,500 random others. Part (a) was never contradicted. Part (b) settles 3,125 of them, all 124 with total at least 2.998, and 805 of the 867 with total at least 2.99. The rest mostly fail because the other lines of the offset do not meet enough squares.

**A warning about Theorem 12.** Its condition is met by all 12,502 packings that were tested. This is weak evidence: the inequality comes from an identity for the total by dropping terms that are never negative, and all tested packings have total at most 3 anyway. It is useful only together with a geometric lower bound for the empty length.

## A packing that needs Theorem 7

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
