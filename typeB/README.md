# Type (B): the complete list and the test

For Theorems 45 to 49 in `PROOFS.md`. All computations use floating point.

```
g++ -O3 -march=native -DK_=3 -o blist blist.cpp && ./blist 600 list_k3.txt      # 90 s: all order graphs with total k^2
g++ -O3 -march=native -DK_=3 -o faces faces.cpp && ./faces list_k3.txt 600 families_k3.txt   # 20 s: families without a cover by k lines
python3 stage2.py 3 families_k3.txt 20000                                       # more than an hour: test of Theorem 45 for whole families
python3 inlist.py 3 list_k3.txt 500 2                                           # independent check that nothing is missing
```

The proof for whole families (Theorem 48), about 100 minutes on two cores:

```
python3 families.py 3 families_k3.txt 40000 0 2     # and the same with 1 2 at the same time
python3 ties_collect.py 0                           # and 1: collects all ties
python3 ties.py                                     # ties with any tilts
```

They need `clarabel`, `pplpy` and `sympy`.

Use `-DK_=2` and `2` for k = 2. `list_k3.txt` (8 MB) is not included, the program writes it again.

- `blist.cpp`: all assignments of the squares to the grid lines at 0+, 1+, … with k² hits on both axes, and then all ways to separate the pairs, as long as the linear program allows total k².
- `faces.cpp`: up to numbering and the 8 symmetries. For a family with a cover by k lines only the parts remain where one of the needed overlaps fails. They are treated again.
- `families_k2.txt`, `families_k3.txt`: the 7 and 594 remaining families. One letter per pair, a + 1·(i left of j) + 2·(j left of i) + 4·(i below j) + 8·(j below i).
- `stage2.py`: the test. The parts of a family where one of the used strict inequalities fails become new families.
- `second.py`, `third.py`: the convex test of Theorem 47 and the ties, for `open_points_k3.txt`, one point in each open family. They need `clarabel`.
- `random_points.py`: the same for random packings. `python3 random_points.py k seconds seed`.
- `control.py`: comparison with real packings. `python3 control.py seed`.
- `inlist.py`: random packings of type (B), made in another way, must lie on a listed face.
