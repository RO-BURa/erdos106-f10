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

## Theorem 7 (rows)

Let P be the only tilted square, with side p, and let e be one of the upright squares, with side e.

**Theorem 7.** Suppose the other k² − 1 squares can be split into k families such that in each family the projections on the x-axis are pairwise disjoint, and the sides of one family add up to at most 1 − p − e. Then total ≤ k. The same holds with the axes exchanged.

*Proof.* Every family has sum at most 1. Add P and e to the special family. ∎

The last condition holds, for example, if the special family avoids an interval of length p + e. So the question is when the gap next to P is long enough for p + e. If P and e lie in a rectangle W × H, then p + e ≤ max(W, H): this is the pair inequality, the first step of the proof for five squares. So Theorem 7 applies in the direction of the longer side, if the families exist there. The next lemma allows neighbours that enter P's box.

## Lemma 8 (corner)

Let P have tilt t with 0 < t < 90°, c = cos t, s = sin t, u = c + s. Its box is [0, pu]². Let the gap around P be [−g_L, pu + g_R] on x and [−g_B, pu + g_T] on y. The numbers g may be negative; then a neighbour enters the box. Let e be an upright square in this gap, beyond P's lower right edge.

**Lemma 8.** If c·g_T + s·g_L ≥ −p(u − 1)²/2, then p + e is at most the length of one of the two gaps.

*Proof.* The lower right edge lies on the line sX − cY = ps². The upper left vertex of e is on the other side of it. Its X is at most pu + g_R − e and its Y is at least e − g_B. So

  s(pu + g_R − e) − c(e − g_B) ≥ ps², that is, (2) e·u ≤ psc + s·g_R + c·g_B.

Suppose p + e > pu + g_B + g_T and p + e > pu + g_L + g_R. Multiply by c/u and s/u and add:

  p + e > pu + (c·g_B + s·g_R)/u + (c·g_T + s·g_L)/u.

With (2) this gives c·g_T + s·g_L < p(u + sc − u²). Since 2sc = u² − 1, the right side is −p(u − 1)²/2. Contradiction. ∎

The other three corners follow by symmetry. The number (u − 1)²/(2u) is the same loss as in the pair inequality of the case k = 2.

## Theorem 9 (few entering squares)

Say that an upright square *enters* P's box if it meets the interior of the box. By the separating axis theorem an entering square is separated from P by the line of an edge of P, since an axis-parallel separating line would keep it out of the box. So its part inside the box lies in one of the four corner triangles, and it enters at one corner.

**Theorem 9.** Let exactly one square P be tilted. Then total ≤ k in each of these cases, for all sizes, tilts and k:

- (a) all entering squares enter at the same corner (in particular, if at most one square enters);
- (b) exactly two squares enter, at opposite corners.

*Proof.* We find a stand-in and use Theorem 3. Let the box be [0, pu]², h = p(u − 1), and 0 < t < 90°. On a vertical line through the box the upright squares outside the box leave at least pu free. So the line is free in the sense of Theorem 3 if the entering squares take at most h of it.

For a square entering at the lower left corner let r and g be the x and y coordinates of its upper right vertex. This vertex lies in the triangle with legs ps and pc, so

  (3) r/(ps) + g/(pc) ≤ 1.

*r and g cannot both exceed h:* otherwise (u − 1)(1/s + 1/c) < 1, but (1/s + 1/c) = u/(sc) = 2u/(u² − 1), so this says 2u < u + 1, which is false. For the other corners the legs may be exchanged, and the same holds.

(a) Let the corner be the lower left one. On the vertical line at x the entering squares lie below the largest g of the squares that meet the line. If x > h, all these squares have r > h, so g ≤ h. So the interval [h, pu], of length p, is free.

(b) Let the squares enter at the lower left corner with r₁, g₁ and at the upper right corner with r₂, g₂, measured from that corner. Both satisfy (3).

*Lines that meet both.* If a vertical line meets both, then r₁ + r₂ ≥ pu. By (3), g₁ + g₂ ≤ pc(2 − (r₁ + r₂)/(ps)) ≤ pc(2 − u/s) = p(c − c²/s), so the line has at least pu − p(c − c²/s) = p(s + c²/s) = p/s ≥ p free. In the same way horizontal lines that meet both have at least p/c free.

*Lines that meet one.* A vertical line that meets only the first square can fail only if g₁ > h, and then r₁ ≤ h. Call this "the first square blocks x". A square cannot block both x and y.

- If at most one of them blocks x, then the vertical lines that fail lie in an end piece of length at most h, and the rest contains a free interval of length p.
- If both block x, then none blocks y, and every horizontal line is free. ∎

For two squares at adjacent corners, and for three corners, the proof does not work: random tests find cases without a stand-in, though rarely. Theorem 11 treats two adjacent corners.

## Proposition 10

**Proposition 10.** Let P be the only tilted square and e an upright square. Suppose no vertical line meets more than k of the other k² − 1 squares, for example because all of them have side above 1/(k + 1). If total > k, then p + e > 1/k.

*Proof.* Suppose p + e ≤ 1/k. The other squares have total T > k − 1/k. For the points a + j/k let M(a) be the number of their hits. Then M(a) ≤ k², and its mean kT is above k² − 1, so M(a) = k² for some a. As in Theorem 1, with k² − 1 squares, T ≤ k − (M(a) − (k² − 1))/k = k − 1/k. Contradiction. ∎

## Theorem 11 (two adjacent corners)

**Theorem 11.** Let exactly one square P be tilted, p ≤ 1/k, and let exactly two squares enter its box, at adjacent corners. Then total ≤ k + p(u − 1)²/2.

*Proof.* Let A enter at the lower left corner with r₁, g₁ and C at the upper left corner with r₂, g₂, measured from the corners, h = p(u − 1), ρ = min(r₁, r₂). As in Theorem 9, r and g of one square cannot both exceed h.

The entering conditions are r₁/(ps) + g₁/(pc) ≤ 1 and r₂/(pc) + g₂/(ps) ≤ 1. Hence

  (4) g₁ + g₂ ≤ pu − r₁c/s − r₂s/c ≤ pu − ρ/(sc).

In particular g₁ + g₂ < pu, so no horizontal line meets both A and C.

- *r₁ ≤ h.* Horizontal lines that meet A are free. Those that meet C can fail only if r₂ > h, and then g₂ ≤ h. So the lines that fail lie in an end piece of length at most h, and there is a stand-in. The case r₂ ≤ h is the same.
- *r₁, r₂ > h.* Then g₁, g₂ ≤ h. Vertical lines with x > ρ meet at most one of A, C and are free. If g₁ + g₂ ≤ h, all vertical lines are free. Otherwise (4) gives ρ < psc = p(u² − 1)/2. Take the interval [h, pu]. Its part that is not free has length at most ρ − h < p(u² − 1)/2 − p(u − 1) = p(u − 1)²/2. Now use Theorem 4. ∎

## Theorem 12 (offset inequality)

**Theorem 12.** Let P be the only tilted square and e an upright square. For an offset a let M(a) be the number of hits of the other k² − 1 squares by the k vertical lines x = a + j/k, and let R(a) be the total length that these squares leave empty on the k lines. If p + e ≤ R(a) + (M(a) − k² + 1)/k for some a outside a finite set, then total ≤ k. The same holds for horizontal lines.

*Proof.* As in Theorem 1, the other squares have total T ≤ (k − R(a)) − (M(a) − (k² − 1))/k. Add p + e. ∎

## Theorem 13 (corner lemma on two lines)

Lemma 8 used one gap around the whole box. It is enough to look at two lines.

Let V be a vertical and H a horizontal line through the interior of P's box, both in general position. On V let B be the top of the nearest other square below P and pu + g_T the height, in box coordinates, of the bottom of the nearest one above P. On H let D be the left side of the nearest other square to the right of P and −g_L the right side of the nearest one to the left. Walls count as squares. Let e be beyond P's lower right edge, its bottom not below B, and its right side not to the right of D.

**Theorem 13.** (a) If c·g_T + s·g_L ≥ −p(u − 1)²/2, then p + e is at most the free length between the neighbours on V or on H.

(b) Suppose further that this holds on V, say, and that on the other k − 1 lines of the same offset the empty length is at least (k² − 1 − M(a))/k. Then total ≤ k.

*Proof.* (a) is the proof of Lemma 8, which uses the lower and the right gap only through e, and adds one inequality for each direction. (b) is Theorem 12. ∎

**Remark.** If V passes close enough to P's top vertex, on the side where a neighbour above covers the vertex, then g_T ≥ 0, whatever enters the box. The same holds for H and the left vertex. So large intrusions can be avoided by choosing the lines well.

