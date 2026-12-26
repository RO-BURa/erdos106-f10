Experiments on upright packings of ten squares (size 0 allowed) with total exactly 3, and what small tilts do to them. Floating point and random samples: evidence, not part of a proof. Units of 1/3. Needs numpy and scipy.

- `tight.py`: random order graphs for which total 3 is possible, and corners of the set of their sizes. `python3 tight.py seed k seconds`.
- `first.py`: first-order effect of tilts at such a packing, as a linear problem with a choice at every contact of two corners. `python3 first.py seed k seconds`.
- `mix.py`: the same inside the families where the sizes can change. `python3 mix.py seed seconds`.
- `lines.py`: smallest weight of axis-parallel lines that meet every square with weight 1 (Theorem 41). `python3 lines.py seed seconds k`.
- `attack.py`: starts from these packings, tilts some squares by up to 0.35 and improves the total. `python3 attack.py seed seconds k`.
- `soft.py`: for packings without a cover by lines: improves the tilts of all squares (0.04 times a direction) to make the total as large as possible, positions and sides at most 0.08 from the start. `python3 soft.py seed seconds k`.
- `zero.py`: the same with a tenth square of fixed small size 0.02 or 0.05 and any tilt, the others tilted by at most 0.06. `python3 zero.py seed seconds k`.
- `classify.py`: the three types of Theorem 42 on random packings. `python3 classify.py seed seconds k`.
- `nearzero.py`: the first-order problem for the grid with a tiny tenth square. `python3 nearzero.py k`, some minutes.
- `nearzero_tilted.py`: the same with a tilted tiny square, its size as the unit, for k = 2, 3, 4. This is where k = 3 and k = 4 differ, see `../OPEN.md`. `python3 nearzero_tilted.py k`, some minutes.
- `exact_near_grid.py`: starts from these solutions and uses exact trigonometry, with a search over the tilts of the other squares. `python3 exact_near_grid.py k` with k = 3 or 4.
- `diagonals.py`: which diagonal conditions the linear problem needs. `nz3.py` is the solver for it and for `wedge.py`.
- `wedge.py`: a tiny square next to a square whose tilt is about the size of the tiny one. `python3 wedge.py k seconds`.

Results: no first-order gain in about 3,300 packings with changing sizes and in about 40 corner types. Of 7,736 packings with positive sizes, 7,371 have a cover by lines of weight 3. For the other 365 the first-order effect was 0 in the examples looked at. `attack.py` found no total above 3 in 2,033 packings with twelve choices of tilts each. In `soft.py` 421 packings without a cover were tested. In 378 of them the loss is at least 0.02 t² for every single tilt t. In the other 43 tilting one square costs only about 0.47 t³ in the best case, and tilting more squares together was never better than tilting one. A first version of this test let the tilted square shrink to size 0 and so reported a loss of 0. That was an artefact. `zero.py` found nothing above 3 from 114 packings. This is weak evidence: for k = 4 the same search, from 33 packings, did not find the known counterexample either.
