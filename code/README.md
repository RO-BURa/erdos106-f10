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
| `offset.py`, `vertex.py`, `lines2.py` | tests of Theorems 12 and 13; run `shape10.py` first |
