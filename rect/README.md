# Rectangles (Theorems 56 to 59)

- `layouts.py`: checks the upright layouts of Lemma 57a with exact fractions, standard library only. A second.
- `forces.py`: looks for balanced forces in a given packing (Theorem 59). Examples: `python3 forces.py 2 4 packings_2x4.txt` (balanced) and `python3 forces.py 3 3 packings_3x3.txt` (not balanced).
- `rect.cpp`: numerical search for packings with a large total in a rectangle, with free tilts. It proves nothing. Results of one to two minutes each:

| rectangle | squares | tilted | best total found |
|---|---|---|---|
| 2 × 2 | 5 | 1 | 4.000000 |
| 2 × 3 | 7 | 1 | 6.000000 (tilted square of size 0) |
| 2 × 3 | 7 | 2, 3, 4, 7, all with tilt ≥ 0.1 | 5.997, 5.991, 5.983, 5.910 |
| 2 × 4 | 9 | 1 | **8.0005** |
- `branch/`: branch and bound for seven squares in a 2 × 3 rectangle (floating point).
