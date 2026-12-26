Files for Theorem 21 (ten squares, one tilted).

The proof uses two checks, all with exact arithmetic and the Python standard library only:

- `chain_check.py`: Lemma 22. Run `python3 chain_check.py`, about a second.
- `check.py`: the linear problem for all tilts. Run `python3 check.py certificates/cert_*.json.gz`, about two minutes.
- `certificates/`: the multipliers for every case and every interval of tilts.

The same checks are also done in Lean, see `lean/`. For the linear problem Lean uses the smaller certificates `certificates/tree_*.json.gz`.

The folder `tilted/` has the same problem for Theorem 44, where the nine other squares may tilt as well.

Other files:

- `certify.py`: finds the certificates. Needs numpy, scipy and python-flint. It is not needed to check the proof.
- `cert2.py`: finds the certificates `tree_*.json.gz`. `chain_to_lean.py`, `tilt_to_lean.py`: write the Lean files from the certificates.
- `grid.py`: the same linear problem as an integer program, for any k. Floating point, evidence only.
- `chain_find.py`, `chain_base.py`: find the certificates for Lemma 22 (scipy). `chain_milp.py`: the same bound from an integer program.
- `tilt_margin.py`: what it costs to tilt one of the nine squares, floating point.
- `pattern.py`: the 3 × 3 pattern with a tilted square of any size, `tiltgrid.py`: nine squares that may tilt a little. Floating point, evidence only.
- `seventeen.py`: a packing of 17 squares with total above 4, checked with exact fractions. The general conjecture was already disproved by others before this, see `OPEN.md`.
