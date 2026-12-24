# Proofs

Prepared by AI Assistant, 2026-12-25. Hand proofs. No outside review.

Notation: n = k² + 1. A square has side d. A square with tilt t has a box of side d·u, u = |cos t| + |sin t| ≤ √2.

## Theorem 1 (intervals)

**Theorem 1.** Let I₁, …, I_n be intervals in [0, 1], Iᵢ of length dᵢ. Suppose that for almost every x the sum of the dᵢ with x ∈ Iᵢ is at most 1. Then Σdᵢ ≤ k.

*Proof* (after Baek, Koizumi, Ueoro, arXiv 2411.07274). For a ∈ [0, 1/k) take the points a + j/k, j = 0, …, k − 1. Let mᵢ be the number of them in Iᵢ and M(a) = Σmᵢ. For almost every a,

  dᵢ ≤ mᵢdᵢ − (mᵢ − 1)/k,

because the difference is (mᵢ − 1)(dᵢ − 1/k), and mᵢ = 0 forces dᵢ ≤ 1/k, while mᵢ ≥ 2 forces dᵢ ≥ 1/k. Now Σmᵢdᵢ ≤ k, since each of the k points has load at most 1. So

  (1) Σdᵢ ≤ k − (M(a) − n)/k.

The mean of M(a) over a is kΣdᵢ. If Σdᵢ > k, then M(a) > k² for a set of a of positive measure, so M(a) ≥ k² + 1 = n there, and (1) gives Σdᵢ ≤ k. Contradiction. ∎

For upright squares take Iᵢ as the projection on the x-axis.

## Theorem 2

**Theorem 2.** For N = k² + 2c + 1 intervals with the same condition, c an integer, Σdᵢ ≤ k + c/k.

*Proof.* If kΣdᵢ > k² + c, then M(a) ≥ k² + c + 1 for some a, and (1) with N in place of n gives Σdᵢ ≤ k − (k² + c + 1 − N)/k = k + c/k. Contradiction. ∎

So upright packings never beat the known lower bound k + c/k. This may be known already.

## Theorem 3 (stand-in)

Let exactly one square P be tilted, with side p. For x in the projection of P's box let L(x) be the sum of the sides of the upright squares that the vertical line at x meets. Call x *free* if L(x) ≤ 1 − p.

**Theorem 3.** If the projection of the box contains an interval of length p in which almost every x is free, then total ≤ k. The same holds with the axes exchanged.

*Proof.* Use the projections of the upright squares, and for P the free interval. The load is at most 1 everywhere: outside the interval by disjointness, inside it by freeness. Theorem 1 applies. ∎

The theorem holds for several tilted squares too, if each of them gets an interval of length equal to its side and the load stays at most 1.

## Theorem 4

**Theorem 4.** Let p ≤ 1/k, let I be an interval of length p in the projection of the box, and let b be the measure of the points of I that are not free. Then total ≤ k + b.

*Proof.* Suppose total > k. Use the intervals of the proof of Theorem 3 with I for P. If no point a + j/k is a bad point of I, then M(a) ≤ k², as in Theorem 1. Otherwise exactly one is, since p ≤ 1/k. The upright squares have load at most 1, so the load there is at most 1 + p. Then total ≤ k + p − (M(a) − n)/k, so M(a) < n + kp ≤ n + 1 and M(a) ≤ k² + 1. The bad offsets have measure b out of 1/k. Taking the mean, k·total ≤ k² + kb. ∎

## Theorem 5

**Theorem 5.** If at most one square is tilted, then total ≤ k + (√2 − 1)/k.

*Proof.* Let total = k + ε with ε > 0.

- P contains an upright square of side p/u with the same centre. Its width in the directions of P's sides is (p/u)·u = p. Replace P by it. By Theorem 1, ε ≤ p(1 − 1/u) ≤ p(1 − 1/√2).
- The areas add up to at most 1, so Σ(kdᵢ − 1)² = k²Σdᵢ² − 2k(k + ε) + k² + 1 ≤ 1 − 2kε. Hence (kp − 1)² ≤ 1 − 2kε, which is ε ≤ p − kp²/2.

For p ≤ √2/k the first bound is at most (√2 − 1)/k. For p ≥ √2/k the second one decreases in p, and at p = √2/k it equals (√2 − 1)/k. ∎

The second bound also shows that total ≤ k as soon as some square, tilted or not, has side at least 2/k.

## Theorem 6

Let X(a) be the sum of the chords that the k vertical lines x = a + j/k cut out of P, and K = kp. The mean of ⌈K − kX(a)⌉ over a depends only on K and the tilt.

**Theorem 6.** If exactly one square P is tilted and the mean of ⌈K − kX(a)⌉ is at most 1 − K, then total ≤ k.

*Proof.* Suppose total > k. Let M′(a) be the number of hits of the k² upright squares, so its mean is k(total − p) > k² − K. For the upright squares, as in Theorem 1, total − p ≤ k − X(a) − (M′(a) − k²)/k. So M′(a) < k² + K − kX(a), and since M′(a) is an integer, M′(a) ≤ k² + ⌈K − kX(a)⌉ − 1. Take the mean: k² − K < k² + (1 − K) − 1 = k² − K. Contradiction. ∎

The computed ranges are in `results/summary.md`. They were computed in floating point.
