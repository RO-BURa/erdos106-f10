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
