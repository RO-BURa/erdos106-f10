Theorem 44: the linear problem for the 3 × 3 grid with a tiny tilted square, when the nine other squares may tilt too.

- `check_free.py`: checks the certificates with exact fractions, standard library only. Run `python3 check_free.py` in this folder, about three minutes. The last line has to end with `RESULT: COMPLETE`.
- `certificates/`: the multipliers for every combination of choices and every interval of tilts.
- `certify_free.py`: finds the certificates. Needs numpy, scipy and python-flint, and about an hour on two cores. Not needed for the check.

The checker rejected a certificate with one changed number and one with a missing case. It has not been checked in Lean.
