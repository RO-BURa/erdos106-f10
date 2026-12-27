# Ten parallel squares (Theorem 52)

The proof is by hand. These files are only a cross-check.

- `lp.py`: for a tilt t, all sets of ten lattice points in the turned container (from a grid of offsets), and a linear program for the largest total.
- `dual.py`: the same linear programs for the three patterns that occur for small t, with their multipliers.
- `spacing.py`: the same for lattices with a slightly smaller spacing, as in Corollary 52b.
- `check.py`: compares these values with the bound of Theorem 52 and tests the chord sums on random offsets.

Needs Python with numpy and scipy.
