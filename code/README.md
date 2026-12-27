Numerical searches in floating point. They need Python 3 with numpy and scipy and run from this folder. They prove nothing. Results vary with the machine, because the searches are limited by time.

| File | What it does |
|---|---|
| `t.py` | base file: real packings by linear programs with fixed tilts, and the relaxation with the pair inequalities. `python3 t.py 100 real:10:10 relax:10:1` |
| `area.py` | the relaxation with the area added |
| `lines.py`, `thr.py` | the condition of Theorem 6 |
| `sur.py`, `sur2.py` | how often a stand-in exists; run `sur2.py` for the condition of Theorem 3 |
| `deep.py`, `look.py` | packings without a stand-in, and the example in `OPEN.md` |
| `conj.py` | counterexamples to idea 4 in `OPEN.md` |
| `big.py` | the test of idea 5 in `OPEN.md` |
| `rule.py`, `move.cpp` | how many squares must move; compile with `g++ -O3 -o move move.cpp`. `rule.py` writes `rule.pkl`, which the next files read |
| `hard.py`, `bins.py` | packings that cannot be scheduled, and splitting into groups |
| `window.py`, `window2.py` | the tests of Theorem 7 and Lemma 8 |
| `rows2.py`, `rect.py` | counterexamples to ideas 6 and 7 in `OPEN.md` |
| `enter.py` | random test of Theorem 9 (300,000 cases each, no failure) |
| `shape10.py` | the table of intrusions in `OPEN.md` |
| `adj.py` | largest totals for two adjacent corners without a stand-in |
| `adjlook.py` | the same, with the coordinates |
| `steps14.py`, `corner.cpp` | Theorem 14: all inequalities of the proof on grids, and a random search for Lemma 15. Compile with `g++ -O3 -o corner corner.cpp` |
| `stand16.py` | how often Theorem 16 and Corollary 18 apply; ten minutes at most |
| `several.py` | checks of Lemma 19 and Theorem 20 |
| `offset.py`, `vertex.py`, `lines2.py` | tests of Theorems 12 and 13; run `shape10.py` first |
| `walls.py` | random tests of Theorems 9, 11 and 24, and the constants in Theorem 25; about a minute |
| `pairs.py` | random test of Theorem 26 and its constants; about a minute |
| `cover.py`, `middle.py` | random tests of Theorem 40: covers by paths, and the bound itself; some minutes, needs scipy |
| `few.py` | random test of Theorem 53 for five to eight squares; a few minutes, needs scipy |
| `strip.py` | random tests of Theorem 55: the inequality for pairs, a search, and real stacks; some minutes, needs scipy |
| `shapes.py` | the tables of labels of Theorem 39, and the largest total that line sums, one path of four per axis and the areas allow when all tilts are 0; some minutes, floating point |
| `free_corners.py` | random test of Lemma 38b with 60,000 pairs of tilted squares; needs shapely, a few minutes |
| `corner_sum.py` | the inequalities in two variables for Theorem 38, on whole rectangles; under a minute. Unlike the other files this one is part of a proof |
| `grid_points.py` | Theorem 36 on random upright squares and on the packing of 17 squares; under a minute |
| `chains.py` | how up to three chains of four squares can overlap, and the largest total that the areas allow (Theorem 35); under a minute |
| `crowded.py` | finds the lines of Theorem 34 in the packing of 17 squares, exact fractions; instant |
| `centre.py` | the bounds of Theorem 29 on grids; about a minute |
| `hits.cpp` | Theorem 32 with the area bounds, for two and three tilted squares |
