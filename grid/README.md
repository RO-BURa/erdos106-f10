Theorem 37: ten squares, exactly one tilted, have total at most 3.

- `cases.py`: the list of cases, about 11 million up to rotations.
- `grid.cpp`: checks cases for an interval of τ = tan t and of K = 3p. Every case that it closes has multipliers that are checked with error bounds, near τ = 0 partly with exact fractions. The arguments are described at the top of `main`.
- `run.py`: writes the lists, runs everything, writes `log.txt`. About three hours on one core.
- `log.txt`: the result. The last line counts the cases and says PROVED if none is left.

Tests:

- `check_cases.py`: changes listed cases at random, tests the conditions of the list directly, and looks the result up. For example `python3 check_cases.py work/21.txt 2 1 20000`. All of 43,000 random valid cases were listed.
- `conditions.cpp`: takes random packings with one tilted square and random grid lines, and tests that the conditions used by `grid.cpp` hold at the true coordinates, and that its formulas for the eight positions relative to P agree with a direct computation. 400,000 packings with 7.4 million conditions, no failure. Build with `g++ -O3 -o conditions conditions.cpp`.
- `endtoend.py`: gives the program the true case of a random packing and the false claim that the total is 0.001 smaller than it is. The program must not accept it. `python3 endtoend.py 1 400` needs `work/grid`; 400 packings, never accepted.
- With the false claims total ≤ 8.95/3, 8.8/3 and 8.6/3 for tan t between 0.1 and 0.11 and the 120,249 cases in `11.txt` the program leaves 409, 1099 and 2161 cases open and prints packings above the claim.

The program uses floating point numbers for the proposals. It has not been checked in Lean and has not been reviewed.
