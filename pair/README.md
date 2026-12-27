# Two tilted squares

For Theorem 50 in `PROOFS.md`. Floating point, about 12 hours of computing time.

```
g++ -O3 -march=native -ffast-math -fno-finite-math-only -o boxC box.cpp
python3 drive.py jobs.txt log_main.txt          # start it once per core, it can be stopped and started again
cp boxC boxS; python3 redo.py; python3 drive.py jobs_rest.txt log_rest.txt     # jobs that stopped for numerical reasons, in smaller boxes
python3 cover.py log_main.txt log_rest.txt      # do the finished jobs cover everything?
```

One job by hand: `./boxC t1lo t1hi t2lo t2hi seconds K1lo K1hi K2lo K2hi part parts`.

- `log_main.txt`: 480 jobs. 12 of them stopped ("BAD"): eleven at a box of tilts that became too small, one with an invalid point from rounding errors. `log_rest.txt`: these 12 again, each in four smaller boxes, with `SOFT=.02`. All 48 are finished.
- `sup.cpp`: a search for good packings with fixed tilts, for comparison.
- `control_box.cpp`, `control_sup.cpp`: the control. The two tilted squares may overlap, so totals above 9 exist. Run `control_box` with `NO37=1` and the goal in `GL`. With tilts 0.4 and 0.3 the search gives 9.70365. The program finds 9.7036 with the goal 9.69 and finds nothing with the goal 9.71. On the box [0.35, 0.45] x [0.25, 0.35] the search gives 9.7323. The program closes everything with the goal 9.735 and finds a packing with the goal 9.728.
