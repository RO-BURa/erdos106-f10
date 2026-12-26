# Results of the numerical searches

Floating point, time-limited, 2026-12-25. Evidence only.

**Real packings, largest total found:** 5 squares, all may be tilted: 2.000000. 10 squares with 1, 2 or 10 tilted: 3.000000. No total above k was found.

**Relaxation, largest total found for 10 squares:** pair inequalities only: 3.000 (none tilted), 3.260 (one), 3.641 (all). With the area and one tilted square: 3.158.

**Theorem 6, sizes covered for k = 3:**

| Tilt | p from |
|---|---|
| 2° | 0.657 |
| 10° | 0.623 |
| 20° | 0.593 |
| 30° | 0.567 |
| 35° | 0.533 |
| 45° | 0.550 |

**Stand-in (Theorem 3), 10 squares, one tilted:** of 75,695 packings met by the search, 75,287 had a stand-in and 408 had none. The largest total without one in this sample was 2.925. A directed search found blocked packings with total 2.99985, so the sample understates this case.

**Four entered corners, blocked to a depth e·p(u − 1), largest total found:**

| Tilt (rad) | e = 0 | e = 0.3 | e = 0.6 |
|---|---|---|---|
| 0.1 | 2.9987 | 2.9987 | 2.9973 |
| 0.3 | 2.9928 | 2.9923 | 2.9831 |
| 0.6 | 2.9858 | 2.9841 | 2.9583 |

**Theorem 7:** its hypothesis holds for 1,382 of 1,389 tested packings without a stand-in, and for 879 of 881 with total at least 2.95. See `OPEN.md`.

**Lemma 8:** 400,000 random cases, no violation.

**Lemma 15:** a random search with up to five squares at a corner, for 45 pairs of size and tilt, found no smaller loss than half of the triangle for p ≤ √2/k. For larger p the loss stayed well above what Theorem 14 needs.

**Theorem 16 and Corollary 18:** share of the packings of ten squares with total at least 2.9 met by a search, all sides at least 0.03:

| Tilted squares | Packings | Theorem 16 applies | Corollary 18 or Theorem 16 applies |
|---|---|---|---|
| 1 | 7,227 | 92.4% | 100% |
| 2 | 5,929 | 34.2% | 77.7% |
| 3 | 4,032 | 7.8% | 37.5% |
| 5 | 2,230 | 0.0% | 1.8% |
| 7 | 1,650 | 0% | 0% |
| 10 | 649 | 0% | 0% |

**Lemma 19 and Theorem 20:** 300,000 random pairs of disjoint tilted squares with overlapping boxes, no violation of Lemma 19. The waste inequality held for all boxes met in searches with 2, 3 and 4 tilted squares (24,962, 33,720 and 45,237).

**Small tilted square, limit problem** (`small/grid.py`): the largest value of 1 + Σu is negative for k = 2 and k = 3 at all tested tilts. For k = 4 it is positive for small tilts, for example +0.00092 at 0.15 radian, which gives packings of 17 squares with total above 4.

**Tilted square in a 3 × 3 pattern** (`small/pattern.py`, integer program solved to optimality for tilts 0.15, 0.4, 0.785 and 3p in [0.2, 0.7]): the largest excess is exactly proportional to p, with the factor of the limit problem (−0.00212, −0.02504, −0.06066).

**Lemma 22:** an integer program for intervals (`small/chain_milp.py`, floating point, solved to optimality) and the exact certificates agree on 17/2, in units of 1/3.

**Theorems 9, 11 and 24** (`code/walls.py`): 6,000 random sets of entering squares at one to four corners: the stand-in of the stated length always existed. 250 random packings of up to ten squares, some upright: the empty area at the walls was always above the bound of Theorem 24.

**Theorem 26** (`code/pairs.py`): 20,000 random pairs of squares, the gap area was at least 1.008 times the bound of step 1.

**Theorem 29** (`code/centre.py`): evaluated on grids of size, tilt and centre, the bounds are 3.1285 and 3.1466 for two and three tilted squares.

**Theorem 32 with the area bounds of Theorem 29** (`code/hits.cpp`, random search over sizes, tilts and shifts): the largest total that both allow is about 3.108 for two and 3.132 for three tilted squares, instead of 3.1290 and 3.1468. Not proved.