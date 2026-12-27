# Grid with a tiny square, all tilts small

For Theorem 49 in `PROOFS.md`. Needs numpy, scipy, and `python-flint` for `exact.py`.

- `leaf.py`: the linear problem at the scale of the tiny square, and the cases at tilt 0.
- `gap.py`: part (i), the largest distance W at tilt 0. Floating point.
- `c1.py`: largest W for some small tilts. Floating point.
- `exact.py`: part (ii) with exact fractions, less than two minutes. Every line has to say PROVED. ("OPEN" in the list of counts are attempts with one column that were settled with another one or with the bound for the sum.)
- `control.py`: `python3 control.py` and `K=4 python3 control.py`. For k = 4, where counterexamples exist, the program finds them.
