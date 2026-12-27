# Waste along the walls (Theorem 51)

- `strips.cpp`: the last step of Theorem 51 (b), for J = 0, …, 4 free squares. Arguments: J, θ in degrees, smallest and largest strip width w, number of halvings. It prints `closed` if every box satisfies the inequality, and otherwise the first box that does not.
- `run.sh`: compiles it and runs the five cases. About a quarter of an hour in total.
- `check_lemmas.py`: random tests of the ingredients (area and chord formulas, the common corner square, half coverage, one strip per free square). This is a test, not part of the proof.
- `log.txt`: the output of both.

The arithmetic is floating point. A box counts as closed if the inequality holds with more than 10⁻⁶ to spare.
