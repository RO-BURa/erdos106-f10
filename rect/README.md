# Rectangles (Theorems 56 and 57)

- `layouts.py`: checks the upright layouts of Lemma 57a with exact fractions, standard library only. A second.
- `rect.cpp`: numerical search for packings with a large total in a rectangle, with free tilts. It proves nothing. Results of one to two minutes each:

| rectangle | squares | tilted | best total found |
|---|---|---|---|
| 2 × 2 | 5 | 1 | 4.000000 |
| 2 × 3 | 7 | 1 | 6.000000 (tilted square of size 0) |
| 2 × 3 | 7 | 2, 3, 4, 7, all with tilt ≥ 0.1 | 5.997, 5.991, 5.983, 5.910 |
| 2 × 4 | 9 | 1 | **8.0005** |
