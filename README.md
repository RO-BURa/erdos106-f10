# Erdős problem #106, case k = 3: ten squares in a unit square

Ten squares with disjoint interiors lie in a unit square, each rotated by any angle. Is the sum of their sides at most 3?

**Status: open. This repository has partial results and failed attempts, not a proof of the full statement.** Four cases are settled by computer-assisted proofs: exactly one tilted square (Theorem 37), any number of tilted squares if all tilts are very small (Theorem 49), two tilted squares with sides at most 1/3 and tilts of at least 11.5° (Theorem 50), and all packings in which enough squares are clearly tilted, for example six by at least 32° or seven by at least 19° (Theorem 51). By hand, the total is at most 3 for ten parallel squares with any common tilt (Theorem 52), and for any number of tilted squares with sides at most 1/6 (Theorem 53). The hand proofs in `PROOFS.md` are short. Theorems 1, 2, 3, 5, 14, 16, 20 and 21, Theorem 9 in a slightly weaker form, and Corollaries 17 and 18 are also proved in Lean (folder `lean/`), without extra hypotheses. The others are hand proofs only, and Theorem 37 also needs a computer program that has not been checked in Lean. Nobody outside this project has reviewed any of it. Everything found by numerical search is marked as such and proves nothing.

AI Assistant was used for the calculations and the writing.

## Why ten squares

The general conjecture says that k² + 1 squares in a unit square have total at most k. It is known for k = 1 and k = 2, and it is **false for every k ≥ 4**: a counterexample with 17 squares was published by C. Silverstein in July 2026 ([repository](https://github.com/Sprite143/erdos-106-counterexample)). According to the [problem page](https://www.erdosproblems.com/106) it is not known whether f(10) = 3. So ten squares are the only open case. A proof has to use k = 3, because the same statement is false for 17 squares even with one small tilted square. See `OPEN.md`.

## What is proved by hand (`PROOFS.md`)

All statements hold for every k and k² + 1 squares, unless noted.

| | Statement |
|---|---|
| Theorem 1, in Lean | Intervals of lengths dᵢ in [0, 1] whose loads dᵢ add up to at most 1 at every point satisfy Σdᵢ ≤ k. This is the argument of Baek, Koizumi and Ueoro for upright squares, stated for intervals. |
| Theorem 2, in Lean | The same for k² + 2c + 1 intervals, with the bound k + c/k. |
| Theorem 3 (stand-in), in Lean | If exactly one square is tilted and its box contains a free interval of length p, then the total is at most k. |
| Theorem 4 | The same with a smaller stand-in: if it is shorter than p by β, the total is at most k + β. |
| Theorem 5, in Lean | One tilted square: total ≤ k + (√2 − 1)/k. For k = 3 this is 3.1381. The area alone gives √10 ≈ 3.1623. |
| **Theorem 21** (k = 3 only; p ≤ 1/6 in Lean) | **Ten squares, one of them tilted with side p: total ≤ 3 + max(0, p − 1/6)**, so total ≤ 3 for p ≤ 1/6, for every tilt and every position of the others. Hand proof plus two finite checks. For p ≤ 1/6 everything is also proved in Lean. |
| Lemma 23 | If k² upright squares form a k × k table and P is a tilted square, the four squares around P stand at one crossing of the table. Short hand proof, for any k. |
| Lemma 22, in Lean (k = 3 only) | Nine upright squares with total above 17/6 form a 3 × 3 pattern. The constant is best possible. |
| **Theorem 14, in Lean** | One tilted square: total ≤ k + (2/3)(√2 − 1)/k. For k = 3 this is **3.0921**; for k = 3 Theorem 37 gives 3. It uses the area that upright squares cannot fill at the corners of the box of the tilted square. |
| **Theorem 16, in Lean** | **Any number of tilted squares.** Choose a side of every square. If for any two squares the boxes are disjoint, or the box of one lies beyond the chosen side of the other, then the total is at most k. Every square is replaced by an upright one inside its box. |
| **Theorem 20, in Lean** | **Two, three or four tilted squares:** total ≤ k + C/k with C = 0.4, 0.453, 0.482. For k = 3 this is **3.1334, 3.1510, 3.1607**. The area alone gives 3.1623. |
| Lemma 19, in Lean | A convex set disjoint from a tilted square meets at most one of the four corner triangles of its box. |
| Corollary 18, in Lean | If this works for all squares but one: total ≤ k + (2/3)(√2 − 1)/k. |
| Corollary 17, in Lean | One tilted square with 4/(u² + 1) ≤ kp ≤ (u² + 1)/2, where u = cos t + sin t: total ≤ k. |
| Theorem 6 | A condition on p and the tilt alone that gives total ≤ k. |
| Theorem 7 (rows) | One tilted square P and one upright square e: if the others form k rows, one of them with room for p + e, then the total is at most k. |
| Theorem 9, in Lean (opposite corners: for one square at each) | One tilted square: if the neighbours enter its box at only one corner, or only at two opposite corners with at most one square at one of them, then the total is at most k. No condition on sizes. |
| **Theorem 11** | **One tilted square, and one corner of its box is not entered: total ≤ k + p(1 − cos t)**, t ≤ 45°, for any number of neighbours. There are sharper values for two and three entered corners. |
| Corollary 11a | One tilted square with p ≤ √2/k: total ≤ 3.0206 for k = 3 if at most two corners of its box are entered. |
| Proposition 10 | One tilted square and total > k: then p + e > 1/k for every other square e, and similar bounds for larger groups. |
| Theorem 24 | How much area tilted squares must leave empty at the walls. |
| **Theorem 25** | **All k² + 1 squares tilted, k ≥ 3: if every sin 2t is at least (k² + 1)/(2k²), then total ≤ k.** For k = 3 this means tilts of at least 16.9° against the walls. With one upright square 24.3° is enough. |
| **Theorem 26** | **Any n squares with sides dⱼ and tilts tⱼ: Σ dⱼ²(1 + \|sin tⱼ cos tⱼ\|/n) ≤ 1.** This sharpens the area bound for every tilted square. |
| **Corollaries 26a, 26b** (k = 3 only) | If ten squares with any tilts have total above 3, the smallest side is at most 0.2698 (this uses a published theorem of Stromquist). From the area with waste alone the total is at most 3.1516. |
| **Theorem 37** (k = 3 only, computer proof) | **Ten squares, exactly one of them tilted: total ≤ 3**, for every side, every tilt and every position. This is best possible. Reduction by hand to a finite list of cases, which a program with proved error bounds checks (`grid/`). Not in Lean, not reviewed. |
| **Theorem 60** | By hand: in a packing of ten squares with the largest total, if this is above 3, either every line parallel to a wall meets at least two squares, or all lines in one of the two directions meet at least three. |
| **Theorem 59** | By hand, any number of squares: in a packing with the largest total there are contact forces between the squares that are balanced, also with torque for the tilted ones, and the total is W·F_x + H·F_y. Together with Corollary 57d this reduces f(10) ≤ 3 to packings that are locked and balanced. In a search the best of them had total 2.930. |
| **Theorem 58** | By hand, every k: in a packing with the largest total, a tilted square that touches only upright squares and walls is held in one of two ways: corners press two opposite sides, or a corner presses a side close to its end. The packing of nine squares in a 2 × 4 rectangle with total 8.0005 is of the second kind. |
| **Theorem 57** | **Every k, any number of tilted squares, any tilts: total ≤ k if the tilted squares can be enclosed in disjoint rectangles, parallel to the walls and cutting no square, with at most five squares in each.** Moreover, if there is a counterexample at all, then there is one in which every tilted square is locked with at least five others (Corollary 57d). For k = 3 also: total ≤ 3 if a line divides the ten squares into five and five, or if the larger part can be divided again. Uses the known values for up to five squares in a rectangle ([stanley-rectangle](https://github.com/RO-BURa/stanley-rectangle), checked in Lean there). With the bounds for six squares from stanley-rectangle (Theorems 13 and 14 there, not in Lean) a line parallel to a wall can only divide a counterexample into three and seven squares. |
| **Theorem 56** | A smaller problem that must be true if f(10) = 3: **seven squares in a 2 × 3 rectangle have total ≤ 6.** Settled if any line parallel to a wall divides them (any tilts), if at most one is tilted, and in some other cases. For nine squares in a 2 × 4 rectangle the analogue is false. |
| **Theorem 55** | By hand: **n squares with any tilts in a rectangle of width x and height H have total ≤ max((n − 1)x, H).** So L + 1 squares in a 1 × L rectangle have total ≤ L. (Also Theorem 1 of [stanley-rectangle](https://github.com/RO-BURa/stanley-rectangle), in Lean.) **Corollary: if lines parallel to a wall divide the ten squares into three or more columns, total ≤ 3, for any tilts.** |
| **Theorem 54** | By hand, every k ≥ 3, any tilts: if a line parallel to a wall separates one or two squares from all others, total ≤ k. The same if any straight line cuts off one square of side at least 2k/(2k² + 1), which is 0.3158 for k = 3. |
| **Theorem 53** | By hand: **if every tilted square has side at most 1/6, the total is at most 3, for any number of tilted squares and any tilts.** It is enough that the sides of two tilted squares add up to at most 1/3, or those of three to at most 1/2. (From four tilted squares on, the areas alone give this.) |
| **Theorem 52** | By hand: **ten parallel squares, tilted by any common angle, have total ≤ 3.** For every k, k² + 1 parallel squares with a tilt of at most 2·arctan(1/(4k)) have total ≤ k. If the tilts differ from a common direction by at most η, total ≤ 3(cos η + sin η). |
| **Theorem 51** | **Any number of tilted squares: a counterexample has at least five squares tilted by less than 32°, four by less than 19°, three by less than 15°, two by less than 12.4° and one by less than 10.1°.** So if six squares are tilted by at least 32°, the total is at most 3, whatever the other four do. By hand if all ten are tilted by at least 11.5°. The other cases are reduced by hand to an inequality in at most four variables, which is checked in floating point (`walls/`). |
| **Theorem 50** (computer, k = 3 only) | **Exactly two tilted squares, both with side at most 1/3 and tilted by at least 0.2 (11.5°): total ≤ 3.** Reduction by hand to a list of cases, checked in floating point (`pair/`). |
| **Theorem 49** (hand and computer, k = 3 only) | **Ten squares, any number of them tilted: there is t₀ > 0 such that total ≤ 3 if no tilt is above t₀.** The proof gives no value for t₀. For k = 4 this is false. |
| **Theorem 48** (hand and computer, k = 3) | No counterexample is close to a packing of type (B), for any number of tilted squares. Together with Theorem 49 this settles small tilts. |
| **Theorem 47** | By hand, every k, any number of tilted squares: the second-order comparison near a packing of type (B), with a convex test. For k = 3 all 329 open families pass it at a general point, 18 of them as ties that need third order. |
| **Theorem 46** (computer, k = 2 and 3) | A complete list of the packings of type (B): 7 families for k = 2 and 594 for k = 3. The test of Theorem 45 closes all of them for k = 2 and 438 for k = 3. |
| **Theorem 45** | By hand, every k, any number of tilted squares: near an upright packing, two squares with aligned sides give one of two exact sum conditions. This leads to a finite test that excludes counterexamples near a packing of type (B). |
| **Theorem 44** (k = 3 only) | No counterexample close to the 3 × 3 grid with a tiny square at any place, if the tiny square is tilted by at least some τ₀ and the others by very little. All squares may tilt. Reduction by hand, then a finite check with exact fractions. For k = 4 this is false. |
| **Theorem 43** | By hand, every k: no counterexample close to the k × k grid with a tiny square at a wall or a corner, if the tiny square is tilted by at least some τ₀ and the others by very little. All squares may tilt. At inner crossings this is false for k = 4. |
| **Theorem 42** | By hand, every k: all upright packings of k² + 1 squares with total k. They are the grid with a square of size 0, packings in k rows, or a third type (B). Consequence: counterexamples with very small tilts, for any number of tilted squares, could only be close to the first or the third kind. |
| **Theorem 41** | By hand, every k, any tilts: if axis-parallel lines of total weight k cross every square with weight 1 through two opposite sides, total ≤ k. This settles everything close to most upright packings with total k, for any number of tilted squares. |
| **Theorem 40** | By hand, every k, any number of tilted squares: total ≤ k plus the sum of the (k − 1)² largest values of p(1 − 1/u). For ten squares only four squares count, so total ≤ 3 + 2·max(1 − 1/u). |
| **Theorem 39** | By hand, any tilts: every pair of squares gets an order on one axis. Ten squares always have a path of four, and without a path of five they have ten different labels in a 4 × 4 table. |
| **Corollary 39a** (k = 3 only) | **Ten squares with any tilts: total ≤ 3.1440.** By hand, from a path of four and the area with waste. The area alone gives 3.1623. |
| **Theorem 38** (k = 3 only, uses Theorem 37) | **Two, three or four tilted squares: total ≤ 3.0770, 3.1089, 3.1345.** With N tilted squares the total is at most 3 plus the sum of p(1 − 1/u) over all tilted squares but one. |
| **Theorem 36** | Grid points: if all squares are upright, a proof of a few lines that the total is at most k. With one tilted square of side at most 1/3 the nine upright squares of a counterexample are almost a 3 × 3 table. This is the idea behind Theorem 37. |
| **Theorem 35** | By hand, any tilts, really uses k = 3: total ≤ 3 if five of the ten squares have pairwise disjoint projections on an axis, or if there are two chains of four such squares without a common square. Two similar cases with three chains are settled too. |
| **Theorem 34** | By hand, for any k and any number of tilted squares: a counterexample has a line that counts at least k + 1 squares, where a tilted square of side p only needs the length p/(u + 1). Consequence: if no vertical line meets two tilted squares and the upright squares are nearly equal, total ≤ k (Corollary 34a). |
| Theorem 32 | Counting lines for any number of tilted squares: a condition on sizes, tilts and total, from the chords on k parallel lines. |
| **Theorem 29** (k = 3 only) | **Two or three tilted squares: total ≤ 3.1290, 3.1468.** This improves Theorem 20. Theorem 38 is better, but uses the computer proof of Theorem 37. |
| Theorem 27 | All squares parallel, with tilt t: total ≤ k/cos t, and total ≤ k if k·sin t or k·cos t is an integer. |
| Theorem 30 (k = 3 only) | If the total is above 3 and the smallest side is at most 0.007, the other nine squares form a 3 × 3 pattern, whatever the tilts are. |
| Theorem 28 | Theorem 16 with small losses, for boxes entered at two adjacent corners. |
| Theorem 12b | One tilted square with p ≤ 1/k and total > k: on most offsets the k parallel lines are nearly full. |
| Theorem 12 (offset) | A sufficient condition for total ≤ k that adds up the empty length on k parallel lines. |
| Theorem 13 | The corner lemma on two freely chosen lines, combined with Theorem 12. |
| Lemma 8 (corner) | When the gap around P has room for p + e, even if neighbours enter P's box a little. |

## What is open

**Two or more tilted squares, at least one of them with a tilt that is not very small.** With exactly one tilted square the total is at most 3 (Theorem 37), and also if all tilts are below some t₀ > 0 (Theorem 49). For two, three, four and any number of tilted squares the bounds are 3.0770, 3.1089, 3.1345 and 3.1440. See `OPEN.md`.

## Files

- `PROOFS.md`: the proofs
- `lean/`: the Lean proofs
- `small/`: the exact certificates and their checker for Theorem 21, and a packing of 17 squares with total above 4
- `OPEN.md`: the remaining case, a hard example, and ideas that failed
- `extremal/`: experiments with upright packings of total 3 and small tilts
- `typeB/`: the list of the packings of type (B) and the checks for Theorems 45 to 49
- `pair/`: the program and the logs for two tilted squares (Theorem 50)
- `parallel/`: a cross-check of Theorem 52 by linear programs
- `rect/`: search and cross-check for squares in rectangles (Theorem 56)
- `walls/`: the check of the last inequality of Theorem 51
- `grid/`: the program for Theorem 37, its list of cases, tests and log
- `code/`: numerical searches, floating point
- `results/summary.md`: what the searches found

## License

[Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/), © 2026 RO-BURa. You may share and adapt the documents and the code, also commercially, if you give credit and say what you changed. The full text is in `LICENSE`.

## 한국어 요약

**상태: 미해결입니다.** 이 저장소에는 부분 결과와 실패한 시도가 들어 있고, 전체 증명은 없습니다. 하나만 기울어진 경우는 컴퓨터를 쓴 증명으로 끝났습니다(정리 37). 계산과 문서 작성에 AI Assistant를 사용했습니다.

- **대역 정리:** 하나만 기울어졌고, 그 자리에 같은 크기의 똑바로 선 정사각형을 대신 넣을 구간이 있으면 합은 k 이하입니다.
- **무조건 성립하는 상한(정리 14):** 하나만 기울어졌으면 합은 k + (2/3)(√2 − 1)/k 이하입니다. 모든 k에 통하고 Lean으로 확인했습니다. k = 3이면 정리 37이 3까지 내립니다.
- **침범이 적은 경우:** 기운 정사각형의 상자에 이웃이 한 귀퉁이로만 들어오거나, 마주 보는 두 귀퉁이로만 들어오고 그중 한쪽은 하나뿐이면 합은 k 이하입니다. 크기 조건은 없습니다.
- **Lean 확인:** 정리 1, 2, 3, 5, 14, 16, 20, 21과 정리 9(조금 약한 꼴), 그리고 따름정리 17, 18은 Lean으로 증명했습니다(`lean/`). 나머지는 손증명이고(정리 37은 프로그램도 필요), 전체가 외부 검토를 받지 않았습니다.
- **여러 개가 기울어진 경우(정리 16):** 각 정사각형을 자기 상자 안에서 같은 크기로 똑바로 세울 수 있는 조건을 줍니다. 모두 세울 수 있으면 합은 k 이하이고, 하나만 빼고 세울 수 있으면 k + (2/3)(√2 − 1)/k 이하입니다. 기울어진 것이 많으면 이 조건은 거의 성립하지 않습니다.
- **두 개에서 네 개가 기울어진 경우(정리 20):** k = 3이면 합은 각각 3.1334, 3.1510, 3.1607 이하입니다. 정리 38로 3.0770, 3.1089, 3.1345까지 내려갑니다. 넓이만 쓰면 3.1623입니다.
- **하나만 기울어진 경우(정리 37):** 기울어진 정사각형이 하나뿐이면 합은 항상 3 이하입니다. 변의 길이, 기울기, 위치에 아무 조건이 없습니다. 손으로 유한개의 경우로 줄인 뒤 프로그램으로 확인했고(`grid/`), 반올림 오차의 한계도 계산했습니다. Lean으로는 확인하지 않았고 외부 검토도 없습니다. 같은 문장이 17개일 때는 거짓입니다.
- **한 귀퉁이가 비어 있는 경우(정리 11):** 하나만 기울어졌고 그 상자의 네 귀퉁이 중 하나로 아무도 안 들어오면 합은 k + p(1 − cos t) 이하입니다(t ≤ 45°).
- **전부 기울어진 경우(정리 51):** 열 개가 모두 벽에 대해 11.5° 이상 기울어졌으면 합은 3 이하입니다.
- **모든 배치에 대한 상한(따름정리 39a):** 기울기에 아무 조건이 없어도 합은 3.1440 이하입니다. 넓이만 쓰면 3.1623입니다. 열 개 중에는 언제나 가로나 세로로 줄을 서는 네 개가 있다는 정리 39와, 빈 넓이를 세는 정리 26에서 나옵니다. 합이 3을 넘으면 가장 작은 변은 0.2698 이하입니다(따름정리 26b, Stromquist의 정리를 인용).
- **많이 기울어진 것이 여섯 개 이상인 경우(정리 51):** 여섯 개가 32° 이상 기울어져 있으면 나머지 네 개의 기울기와 상관없이 합은 3 이하입니다. 손으로 줄인 뒤 프로그램으로 확인했습니다(`walls/`).
- **기울어진 것이 모두 작은 경우(정리 53):** 기울어진 정사각형의 변이 모두 1/6 이하이면, 몇 개이든 몇 도이든 합은 3 이하입니다. 손증명입니다.
- **더 작은 문제(정리 56):** f(10) = 3이 맞다면 2 × 3 직사각형에 넣은 정사각형 일곱 개의 합도 6 이하여야 합니다. 벽과 평행한 직선으로 나뉘는 경우 등은 해결했고, 전체는 아직 열려 있습니다. 2 × 4에 아홉 개인 경우는 거짓입니다.
- **세로 기둥으로 나뉘는 경우(정리 55):** 벽에 평행한 직선들이 열 개를 세 무리 이상으로 나누면 합은 3 이하입니다. 몇 개씩 나뉘든, 몇 도로 기울든 상관없습니다. 폭 x, 높이 H인 띠 안의 정사각형 n개의 합이 max((n − 1)x, H) 이하라는 정리에서 나옵니다. 손증명입니다.
- **작은 무리로 묶이는 경우(정리 57):** 기울어진 정사각형들을, 아무것도 자르지 않고 서로 겹치지 않는 직사각형들로 감쌀 수 있고 한 직사각형에 다섯 개 이하만 들어 있으면 합은 3 이하입니다. 기울어진 개수와 각도에는 조건이 없습니다. 그런 직사각형 안은 똑바른 배치로 바꿔도 합이 줄지 않기 때문입니다. 그래서 반례가 있다면, 기울어진 정사각형마다 적어도 다섯 개와 맞물려 있는 반례도 있습니다. 다섯 개까지의 정확한 최댓값([stanley-rectangle](https://github.com/RO-BURa/stanley-rectangle))을 씁니다.
- **직선으로 갈라지는 경우(정리 54):** 벽에 평행한 직선으로 한 개나 두 개를 나머지와 갈라놓을 수 있으면 합은 3 이하입니다. 변이 6/19 이상인 정사각형 하나를 아무 방향의 직선으로 잘라낼 수 있어도 같습니다. 기울기에는 조건이 없고 손증명입니다.
- **모두 평행한 경우(정리 52):** 열 개의 기울기가 모두 같으면 몇 도이든 합은 3 이하입니다.
- **하나만 기울어진 경우(정리 21, k = 3 전용):** 기울어진 것의 변이 p이면 합은 3 + max(0, p − 1/6) 이하입니다. 그래서 p가 1/6 이하이면 3 이하입니다. 기울기와 나머지 배치에는 조건이 없습니다. 손증명과 유한 검사 두 개로 되어 있고, p ≤ 1/6인 경우는 전부 Lean으로도 증명했습니다.
- **왜 열 개인가:** 일반 추측은 k ≥ 4에서 거짓으로 밝혀졌습니다(2026년 7월, 정사각형 17개짜리 반례). k = 1, 2는 참이고, 남은 경우는 k = 3, 곧 정사각형 열 개뿐입니다.
- **줄 정리:** 나머지를 k개의 줄로 나눌 수 있고, 그중 한 줄에 P와 작은 정사각형 하나가 함께 들어갈 자리가 있으면 합은 k 이하입니다.
- **남은 것:** 두 개 이상 기울어진 경우입니다. 지금 상한은 두 개 3.0770, 세 개 3.1089, 네 개 3.1345, 그 이상은 3.1440입니다(정리 38, 따름정리 39a).
- **라이선스:** CC BY 4.0. 출처를 밝히고 바꾼 점을 표시하면 자유롭게 쓸 수 있습니다.
