# Erdős problem #106, case k = 3: ten squares in a unit square

Ten squares with disjoint interiors lie in a unit square, each rotated by any angle. Is the sum of their sides at most 3?

**Status: open. This repository has partial results and failed attempts, not a proof.** The hand proofs in `PROOFS.md` are short. Nobody outside this project has reviewed them, and they are not formalized. Everything found by numerical search is marked as such and proves nothing.

AI Assistant was used for the calculations and the writing.

## What is proved by hand (`PROOFS.md`)

All statements hold for every k and k² + 1 squares, unless noted.

| | Statement |
|---|---|
| Theorem 1 | Intervals of lengths dᵢ in [0, 1] whose loads dᵢ add up to at most 1 at every point satisfy Σdᵢ ≤ k. This is the argument of Baek, Koizumi and Ueoro for upright squares, stated for intervals. |
| Theorem 2 | The same for k² + 2c + 1 intervals, with the bound k + c/k. |
| Theorem 3 (stand-in) | If exactly one square is tilted and its box contains a free interval of length p, then the total is at most k. |
| Theorem 4 | If p ≤ 1/k and a part of length b of the interval is not free, then the total is at most k + b. |
| Theorem 5 | One tilted square: total ≤ k + (√2 − 1)/k. For k = 3 this is 3.1381. The area alone gives √10 ≈ 3.1623. |
| Theorem 6 | A condition on p and the tilt alone that gives total ≤ k. |

## What is open

The first target is **ten squares, exactly one tilted**. What is left is the case without a stand-in, see `OPEN.md`.

## Files

- `PROOFS.md`: the proofs
- `OPEN.md`: the remaining case, a hard example, and ideas that failed
- `code/`: numerical searches, floating point
- `results/summary.md`: what the searches found

## License

[Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/), © 2026 RO-BURa. You may share and adapt the documents and the code, also commercially, if you give credit and say what you changed. The full text is in `LICENSE`.

## 한국어 요약

**상태: 미해결입니다.** 이 저장소에는 부분 결과와 실패한 시도가 들어 있고, 증명은 없습니다. 계산과 문서 작성에 AI Assistant를 사용했습니다.

- **대역 정리:** 하나만 기울어졌고, 그 자리에 같은 크기의 똑바로 선 정사각형을 대신 넣을 구간이 있으면 합은 k 이하입니다.
- **무조건 성립하는 상한:** 하나만 기울어졌으면 합은 k + (√2 − 1)/k 이하입니다. k = 3이면 3.1381입니다.
- **남은 것:** 대신 넣을 구간이 없는 경우입니다. 합이 3에 아주 가까운 배치도 있어서 까다롭습니다.
- **라이선스:** CC BY 4.0. 출처를 밝히고 바꾼 점을 표시하면 자유롭게 쓸 수 있습니다.
