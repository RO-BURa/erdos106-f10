# Proofs

Prepared by AI Assistant, 2026-12-25. Hand proofs. Theorems 1, 2, 3, 5, 14, 16 and 20, Theorem 21 for p ≤ 1/6, Theorem 9 (part (b) for one square at each corner), Lemmas 15, 19, 22 and 23 and Corollaries 17 and 18 are also proved in Lean, see `lean/`. No outside review.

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

## Theorem 4 (smaller stand-in)

**Theorem 4.** Let P be the only tilted square and 0 ≤ β < p. If some interval J ⊂ [0, 1] of length p − β satisfies L(x) ≤ 1 − p + β for almost every x in J, then total ≤ k + β. The same holds with the axes exchanged.

*Proof.* Use the projections of the upright squares and J for P. The load is at most 1 everywhere, so Theorem 1 gives total − β ≤ k. ∎

For β = 0 this is Theorem 3. So if total = k + ε, then for every β < ε each interval of length p − β contains lines on which the upright squares take more than 1 − p + β.

## Theorem 5

**Theorem 5.** If at most one square is tilted, then total ≤ k + (√2 − 1)/k.

*Proof.* Let total = k + ε with ε > 0.

- P contains an upright square of side p/u with the same centre. Its width in the directions of P's sides is (p/u)·u = p. Replace P by it. By Theorem 1, ε ≤ p(1 − 1/u) ≤ p(1 − 1/√2).
- The areas add up to at most 1, so Σ(kdᵢ − 1)² = k²Σdᵢ² − 2k(k + ε) + k² + 1 ≤ 1 − 2kε. Hence (kp − 1)² ≤ 1 − 2kε, which is ε ≤ p − kp²/2.

For p ≤ √2/k the first bound is at most (√2 − 1)/k. For p ≥ √2/k the second one decreases in p, and at p = √2/k it equals (√2 − 1)/k. ∎

*Without areas.* The second bound also follows from vertical lines, and the Lean proof goes this way. Let X(a) be the sum of the chords that the k lines x = a + j/k cut out of P. As in Theorem 1, the k² upright squares have total T ≤ k − X(a) − (M(a) − k²)/k, where M(a) counts their hits. The means over a are kp² for X and kT for M. Hence T ≤ 2k − kp² − T, that is T ≤ k − kp²/2.

*Limit of the method.* For a tilt of 45° and p = √2/k both bounds in the proof are equal to (√2 − 1)/k, and X(a) is constant, so Theorem 6 and its variants give the same number there. Theorem 14 improves the constant by using the shape of the box.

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
- (b) squares enter only at two opposite corners, and at one of the two at most one square enters.

*Proof.* We find a stand-in and use Theorem 3. Let the box be [0, pu]², h = p(u − 1), and 0 < t < 90°. On a vertical line through the box the upright squares outside the box leave at least pu free. So the line is free in the sense of Theorem 3 if the entering squares take at most h of it.

For a square entering at the lower left corner let r and g be the x and y coordinates of its upper right vertex. This vertex lies in the triangle with legs ps and pc, so

  (3) r/(ps) + g/(pc) ≤ 1.

*r and g cannot both exceed h:* otherwise (u − 1)(1/s + 1/c) < 1, but (1/s + 1/c) = u/(sc) = 2u/(u² − 1), so this says 2u < u + 1, which is false. For the other corners the legs may be exchanged, and the same holds.

(a) By Theorem 16, P can be replaced by an upright square of the same side. (With intervals: for the lower left corner the interval [h, pu] is free, since every entering square that meets it has g ≤ h.)

(b) Let one square, with r₂, g₂, enter at the upper right corner, measured from that corner, and any number at the lower left corner. All satisfy (3).

*Lines that meet both corners' squares.* On a vertical line let r₁, g₁ belong to the square from the lower left that reaches highest. Then r₁ + r₂ ≥ pu. By (3), g₁ + g₂ ≤ pc(2 − (r₁ + r₂)/(ps)) ≤ pc(2 − u/s) = p(c − c²/s), so the line has at least pu − p(c − c²/s) = p(s + c²/s) = p/s ≥ p free. In the same way horizontal lines that meet both have at least p/c free.

*Lines that meet squares from one corner.* A vertical line can fail only if a square on it has g > h, and then r ≤ h, so the line is within h of the end of the box where the square enters. Say that such a square blocks x, and one with r > h blocks y. One square cannot block both.

- If the single square does not block x, the vertical lines that fail lie in one end piece of length at most h, and the rest contains a free interval of length p.
- If it blocks x, it does not block y, and the same holds for the horizontal lines. ∎

What is left at two opposite corners is the case with at least two entering squares at each of them. Theorem 11 bounds the total there, and for adjacent and three corners.

## Proposition 10 (small groups)

**Proposition 10.** Let P be the only tilted square. If total > k, then any m of the squares that include P have total more than ⌊m/2⌋/k. In particular p + e > 1/k for every upright square e.

*Proof.* The other k² + 1 − m squares are upright, and k² + 1 − m ≤ k² + 2c + 1 for c = −⌊m/2⌋. By Theorem 2 they have total at most k − ⌊m/2⌋/k. (For fewer intervals than N the bound (1) is only better.) ∎

**With more tilted squares.** Each tilted square contains an upright one of side p/u. So for any m squares

  (sum of these m) > ⌊m/2⌋/k − Σ pⱼ(1 − 1/uⱼ),

with the last sum over the tilted squares that are not among the m. In particular, if exactly m squares are tilted and total > k, then their sides have sum more than ⌊m/2⌋/k.

**By area, for any tilts.** If total ≥ k, then any m squares have total at least (m − √m)/k and at most (m + √m)/k. In units of 1/k the areas give Σ(d − 1)² ≤ 1 for all squares, as in Theorem 5, and Cauchy's inequality gives |Σ(d − 1)| ≤ √m for any m of them. So every side is at most 2/k, and below 2/k if total > k, and any two squares have total at least (2 − √2)/k.

## Theorem 11 (which corners are entered)

Let P be the only tilted square, c = cos t, s = sin t, and u = c + s. For the formulas exchange c and s if necessary, so that c ≥ s. Any number of squares may enter at a corner.

**Theorem 11.** total ≤ k + βp, where β depends on the corners of P's box at which squares enter:

| Corners entered | β | at 45° |
|---|---|---|
| at most one | 0 | 0 |
| two opposite | (1 − c)(u − 1)/(s + 2c) | 0.0572 |
| two adjacent | (1 − s)(1 − c)/(1 + sc) = (u − 1)²/(u² + 1) | 0.0572 |
| three | (1 − c)(c + s − s²)/(c + s + s²c) | 0.1515 |
| four | 1 − 1/u | 0.2929 |

In the first four rows β ≤ 1 − c. **So if one corner of the box is not entered, the excess is at most p(1 − cos t), which is quadratic in the tilt.**

*Proof.* Take p = 1; the box is [0, u]². The first row is Theorem 9 (a), and the last one is the first bound in Theorem 5. For the others we use Theorem 4 with an interval J in the box. On a line through the box the upright squares outside the box leave at least u free. So we need an interval of length 1 − β on whose lines the entering squares take at most u − 1 + β.

*What a corner can take.* All squares that enter at a corner have their inner vertex in the corner triangle, whose legs are s and c. On a line at distance z from the corner, squares with inner vertex (r, g) are met only if r ≥ z. So together they take at most b(1 − z/a)⁺, where a is the leg across the lines and b the leg along them. This holds for any number of squares, since only the one that reaches farthest counts.

*Two adjacent corners,* say on the left. One has a = s, b = c, the other a = c, b = s. On the vertical line x they take together at most c + s − x(c/s + s/c) = u − x/(sc) for x ≤ s, and the condition u − x/(sc) ≤ u − 1 + β holds for x ≥ sc(1 − β). (Beyond x = s only the second term is left, s(1 − x/c) ≤ s − s²/c, which is at most u − 1 since c² − c + s² ≥ 0.) So J = [sc(1 − β), u] works if u − sc(1 − β) ≥ 1 − β, that is β(1 + sc) ≥ 1 + sc − u. And (u − 1)² = 2(1 − s)(1 − c) = 2(1 + sc − u), 2(1 + sc) = u² + 1.

*Two opposite corners.* Choose the direction of the lines so that a = c and b = s at both corners. One corner alone takes at most s(1 − z/c), which is at most u − 1 + β for z ≥ (c/s)(1 − c − β). Lines that both corners reach have z + z′ = u, and there the two take s(2 − u/c) = s(c − s)/c ≤ u − 1, because this says c² + s² ≥ c. So J is the box without two end pieces of this length, and we need u − 2(c/s)(1 − c − β) ≥ 1 − β. Equality holds for β = (s(1 − u) + 2c(1 − c))/(s + 2c), and the numerator is s − s² − sc + 2c − 2c² = (1 − c)(u − 1).

*Three corners.* Two adjacent ones lie on one side, and the third one on the opposite side. The third one has a = c, b = s either for the vertical or for the horizontal lines. In either direction two adjacent corners lie on one side and one on the other, so we may choose this direction. The two adjacent ones need z ≥ sc(1 − β), the third one z′ ≥ (c/s)(1 − c − β). Lines that the third corner and one of the two others reach are harmless for the same reason as before, since beyond x = s only the corner with a = c is left on the other side. We need u − sc(1 − β) − (c/s)(1 − c − β) ≥ 1 − β. Equality holds for β = (s(1 + sc − u) + c(1 − c))/(s + s²c + c), and the numerator is (1 − c)(s(1 − s) + c).

*β ≤ 1 − c.* In the second row u − 1 ≤ s + 2c, in the third 1 − s ≤ 1 + sc, in the fourth c + s − s² ≤ c + s + s²c. ∎

For two opposite corners β is at most the value for two adjacent ones: (1 − s)(s + 2c) − (u − 1)(1 + sc) = c(c − s)(1 + c) ≥ 0.

**Corollary 11a.** Let p ≤ √2/k. If squares enter at only two corners, then total ≤ k + 0.0617/k, for k = 3 at most 3.0206. If they enter at three corners, then total ≤ k + 0.1582/k, for k = 3 at most 3.0528 (the maximum of an explicit function of the tilt, computed numerically).

*Proof.* Units as in Theorem 14. A corner that is not entered wastes its whole triangle, ab/2, and an entered one at least ab/4, including the terms (1 − d)². With j entered corners (5) becomes E ≤ K − K²/2 − (8 − j)ab/8 = K − qK², q = 1/2 + (8 − j)sc/8. Also E ≤ βK. The first bound decreases for K ≥ 1/(2q), and the two meet at K = (1 − β)/q ≥ 1/(2q). So E ≤ β(1 − β)/q. For j = 2 take β = (u − 1)²/(u² + 1), which is allowed for opposite corners too, since β(1 − β) increases for β < 1/2. Then the bound is 16u(u − 1)²/((u² + 1)²(3u² + 1)). Its logarithmic derivative is at least 2/(u − 1) − 4u/(u² + 1) − 6u/(3u² + 1) > 4.8 − 2 − 1.8 > 0 on 1 < u ≤ √2, so the maximum is at √2: 0.0572·0.9428/0.875 = 0.0617. ∎

**Corollary 11b (near the walls).** Let the box of P have distance at most γ from a wall, and p(1 + c) + γ ≤ 1/k, c ≥ s. Then no square enters at the two corners of the box next to this wall, or total ≤ k. So total ≤ k + p(u − 1)²/(u² + 1). If the same holds for two walls that meet, then total ≤ k.

*Proof.* A square e that enters at one of these corners lies between the wall and the corner triangle, so e < γ + pc and p + e < 1/k. By Proposition 10 total ≤ k. With two such walls at most one corner is left. ∎

## Theorem 12 (offset inequality)

**Theorem 12.** Let P be the only tilted square and e an upright square. For an offset a let M(a) be the number of hits of the other k² − 1 squares by the k vertical lines x = a + j/k, and let R(a) be the total length that these squares leave empty on the k lines. If p + e ≤ R(a) + (M(a) − k² + 1)/k for some a outside a finite set, then total ≤ k. The same holds for horizontal lines.

*Proof.* As in Theorem 1, the other squares have total T ≤ (k − R(a)) − (M(a) − (k² − 1))/k. Add p + e. ∎

**Theorem 12b (most offsets are nearly full).** Let P be the only tilted square and total = k + ε with ε > 0, and let v = p − ε < 1/k. For an offset a ∈ [0, 1/k) let R(a) be the total length that the upright squares leave empty on the k lines x = a + j/k. Then R(a) ≤ v on a set of offsets of measure at least 1/k − v. The same holds for horizontal lines.

*Proof.* The k² upright squares have total T = k − v. As in Theorem 1, T ≤ k − R(a) − (M(a) − k²)/k, so M(a) − k² ≤ k(v − R(a)) < 1. M(a) is an integer. So M(a) ≤ k², and M(a) ≤ k² − 1 if R(a) > v. The mean of M(a) is kT = k² − kv. So the offsets with R(a) > v have measure at most v. ∎

So for p ≤ 1/k the free lines in Theorem 4 need not form an interval: if L(x) ≤ 1 − p + β on a set of lines of measure p − β, no two of them at a distance that is a multiple of 1/k, then total ≤ k + β. (If ε > β, these lines have R > v, but their measure is above v.) In a counterexample with p ≤ 1/k most offsets are nearly full, in both directions, although every line through the box of P leaves some room there.

## Theorem 13 (corner lemma on two lines)

Lemma 8 used one gap around the whole box. It is enough to look at two lines.

Let V be a vertical and H a horizontal line through the interior of P's box, both in general position. On V let B be the top of the nearest other square below P and pu + g_T the height, in box coordinates, of the bottom of the nearest one above P. On H let D be the left side of the nearest other square to the right of P and −g_L the right side of the nearest one to the left. Walls count as squares. Let e be beyond P's lower right edge, its bottom not below B, and its right side not to the right of D.

**Theorem 13.** (a) If c·g_T + s·g_L ≥ −p(u − 1)²/2, then p + e is at most the free length between the neighbours on V or on H.

(b) Suppose further that this holds on V, say, and that on the other k − 1 lines of the same offset the empty length is at least (k² − 1 − M(a))/k. Then total ≤ k.

*Proof.* (a) is the proof of Lemma 8, which uses the lower and the right gap only through e, and adds one inequality for each direction. (b) is Theorem 12. ∎

**Remark.** If V passes close enough to P's top vertex, on the side where a neighbour above covers the vertex, then g_T ≥ 0, whatever enters the box. The same holds for H and the left vertex. So large intrusions can be avoided by choosing the lines well.

## Theorem 14 (waste at the corners of the box)

**Theorem 14.** If exactly one square is tilted, then total ≤ k + (2/3)(√2 − 1)/k. For k = 3 this is 3.0921.

The area bound in Theorem 5 ignores that the four corner triangles of P's box cannot be filled well. An upright square covers at most half of such a triangle, and further squares in it help only if they are small, which costs elsewhere.

**Units.** Lengths are measured in units of 1/k. Then the big square has side k, P has side K = kp, and total = k + ε becomes Σ = k² + E, E = kε. Let 0 < t < 90°. Each corner triangle has legs a and b, where {a, b} = {Ks, Kc}. So a² + b² = K², a + b = Ku and ab = K²sc = K²(u² − 1)/2. Its area is ab/2. Put E* = (2/3)(√2 − 1) = 0.27614….

**Gain.** Let an upright square of side d enter at a corner and cover the area w of the corner triangle. Its gain is w − (1 − d)². By Theorem 9 (first paragraph) its part inside the box lies in one corner triangle.

**(5)** *If the gains at each corner add up to at most γ, then E ≤ K − K²/2 − 2(ab/2 − γ).*

*Proof.* (In Lean this step needs no tilted areas: P and its corner triangles together are the box, so it is an inequality for upright squares and one upright box.) The areas satisfy Σd² ≤ k² − Σ(ab/2 − covered), with the second sum over the four corners. So Σ(d − 1)² = Σd² − 2Σd + k² + 1 ≤ 1 − 2E − Σ(ab/2 − covered). On the left keep (K − 1)² and the terms (1 − d)² of the entering squares. Then (K − 1)² ≤ 1 − 2E − 4(ab/2 − γ). ∎

### Lemma 15 (gains at one corner)

Let σ, τ ≥ 0, σ + τ ≤ 1, x⁺ = max(x, 0), and

  φ(σ) = (a(1 − σ) + 2)²/(4(1 + a/b)) − 1,  ψ(τ) = (b(1 − τ) + 2)²/(4(1 + b/a)) − 1.

**Lemma 15.** Suppose ab/(a + b) ≤ 1/2 and K ≤ 1.67. Then the gains at one corner add up to at most the maximum of F(σ, τ) = abστ + φ(σ)⁺ + ψ(τ)⁺ over all σ, τ ≥ 0 with σ + τ ≤ 1.

*Proof.* Put the corner at the origin and the triangle at x/a + y/b ≤ 1, x, y ≥ 0. The upper right vertex of every entering square lies in the triangle. Drop all squares whose gain is not positive.

*Squares with left side at x ≥ 0 and bottom at y ≥ 0.* They have d(1/a + 1/b) ≤ 1, so d ≤ 1/2, and the gain is at most d² − (1 − d)² = 2d − 1 ≤ 0. They were dropped.

*The square O that contains the origin,* if there is one, has its upper right vertex at (τa, σb) with σ + τ ≤ 1. Its gain is at most abστ. If there is none, put σ = τ = 0.

*Upper squares:* those that cross x = 0 and have their bottom at y ≥ 0. Any two of them, and any of them and O, have x-projections with a common interval. So they are stacked, and all lie above y = σb. If only one is left, with side d, its right side is at most at a(1 − σ − d/b). With α = a(1 − σ) and ρ = a/b its gain is at most

  αd − ρd² − (1 − d)² = −(1 + ρ)d² + (α + 2)d − 1 ≤ φ(σ).

*Several upper squares.* We show by induction on their number that their gains add up to at most φ(σ)⁺. Let d be the side of the lowest one. The others lie above its top, so with α as above they gain at most φ₁⁺, where φ₁ = (α − ρd + 2)²/(4(1 + ρ)) − 1 is an upper bound for φ at this height. If φ₁ ≤ 0, one square is left. Otherwise we need

  (α − ρd)d − (1 − d)² + (α − ρd + 2)²/(4(1 + ρ)) − 1 ≤ (α + 2)²/(4(1 + ρ)) − 1.

This is a quadratic inequality in d. It holds for all d if (α + 2)²(2 + ρ) ≤ 4(1 + ρ)(2 + 3ρ). It is enough to have this for α = a. After multiplying out and dividing by ρ it says

  8b + 4a + 2ab + a² ≤ 16 + 12a/b.

Here a, b ≤ 1.67. If a ≤ 1.54, use 12a/b ≥ 7.18a, 8b ≤ 13.36 and 2ab ≤ 3.34a: it remains to see that 0.16a + a² ≤ 2.64, which is true. If a > 1.54, then b² ≤ 1.67² − 1.54², so b < 0.65, and the left side is below 5.2 + 6.7 + 2.2 + 2.8 = 16.9, the right side above 28.

*Right squares,* those that cross y = 0 and have their left side at x ≥ 0, are treated in the same way with a and b exchanged. They lie to the right of x = τa, and their gains add up to at most ψ(τ)⁺. ∎

One square covers at most τa·σb with σ + τ ≤ 1, so at most ab/4.

### The maximum of F

For fixed σ, F is convex in τ. So the maximum is taken at τ = 0 or at τ = 1 − σ. For τ = 0, F decreases in σ, so there it is at most φ(0)⁺ + ψ(0)⁺. This leaves four cases. Note ab/(a + b) ≤ (a + b)/4 ≤ K√2/4.

1. *τ = 1 − σ, no positive part.* F = abσ(1 − σ) ≤ ab/4.
2. *Only φ positive* (this includes σ = 0, τ = 0). Put w = 1 − σ. Then ab/4 − F = aH(w)/(4(a + b)), where H(w) = (3ab + 4b²)w² − 4b(a + b + 1)w + ab + b² + 4, and

  min H = (a + b)(12 − 8b − ab)/(3a + 4b).

  So F ≤ ab/4 + a(8b + ab − 12)⁺/(4(3a + 4b)). The case of ψ alone is the same with a and b exchanged.
3. *τ = 1 − σ, both positive.* Here φ(σ) + ψ(τ) = ab(a(1 − σ)² + bσ²)/(4(a + b)) + ab/(a + b) − 1, so F ≤ ab/4 + ab/4 + ab/(a + b) − 1.
4. *σ = τ = 0, both positive.* F = φ(0) + ψ(0) = ab/4 + 2ab/(a + b) − 1.

### Proof of Theorem 14

By Theorem 5 (first part) E ≤ K(1 − 1/u). So let K(1 − 1/u) > E*.

**K ≤ √2.** Then ab ≤ K²/2 ≤ 1 and ab/(a + b) ≤ 1/2, so Lemma 15 applies. In case 3, F ≤ ab/4 + 1/4 + 1/2 − 1 < ab/4. In case 4, F ≤ ab/4. In case 2, b(a + 8) ≤ 12 is needed for a² + b² ≤ 2: we have 8b + ab ≤ 8b + b√(2 − b²), whose maximum is below 11.5. (For b ≤ 1.3 it is at most 10.4 + 1. For 1.3 ≤ b ≤ √2 we have √(2 − b²) ≤ 1.1·√(1.4143 − b)·1.53, and 8b + 2.39√(1.4143 − b) ≤ 11.32 + 2.39²/32 < 11.5.) So the gains at a corner add up to at most ab/4, and (5) gives

  E ≤ K − K²/2 − ab/2 = K − K²(u² + 1)/4.

Compare with E ≤ K(1 − 1/u). At K₀ = 4/(u(u² + 1)) both bounds are equal to f(u) = 4(u − 1)/(u²(u² + 1)). The first increases in K, the second decreases for K ≥ 2/(u² + 1), and K₀ ≥ 2/(u² + 1). So E ≤ f(u). The sign of f′ is that of −3u³ + 4u² − u + 2, which decreases for u ≥ 1 and is 0.1005… at u = √2. So f increases on [1, √2], and E ≤ f(√2) = E*.

**K > √2.**
- If K ≥ 1.67, then E ≤ K − K²/2 < 0.2756 < E*.
- If K ≤ E* + (u² + 1)/2, replace P by a square P′ ⊂ P of side √2 with the same tilt. The first part of the case K ≤ √2 holds for P′ and gives E − K + √2 ≤ √2 − (u² + 1)/2, that is E ≤ K − (u² + 1)/2 ≤ E*.
- In the remaining case √2 < K < 1.67 and u² < 2(K − E*) − 1 < 1.79. Then ab = K²(u² − 1)/2 < 1.11 and ab/(a + b) = K(u² − 1)/(2u) < 0.4931. From K(1 − 1/u) > E* we get u > K/(K − E*), so

  ab > E*(2K − E*)(K/(K − E*))²/2 > 0.138·2.55·1.43 > 0.5.

  By (5) it is enough that the gains at a corner add up to at most ab/2 − (√2 − 1)/6, because K − K²/2 ≤ √2 − 1. Here (√2 − 1)/6 < 0.0691, and ab/4 − 0.0691 > 0.11ab. Go through the four cases. Case 1 is clear.

  *Case 2.* If 8b + ab > 12, then b > (12 − 1.11)/8 > 1.36, so b² > 1.84. Since 8b + ab − 12 < 13.36 + 1.11 − 12 = 2.47 and 3a + 4b ≥ 4b, the extra term is at most 2.47ab/(16b²) < 0.084ab. Good. The same holds with a and b exchanged.

  *Case 3.* ab/(a + b) − 1 < −0.5 < −0.0691. Good.

  *Case 4.* 2ab/(a + b) − 1 < 0 < ab/4 − 0.0691. Good. ∎

**Remarks.** The two inequalities meet at the worst point: a tilt of 45° and p = (2√2/3)/k. There Theorem 1 is used for a much smaller square instead of P, and four entering squares would each have a vertex at the middle of a side of P. The steps were also checked on grids, `code/steps14.py`, and Lemma 15 by a random search, `code/corner.cpp`.

## Theorem 16 (straightening, any number of tilted squares)

Let P be a square with side p, tilt t in [0°, 90°] and box [0, pu]², and let h = p(u − 1). For the lower left side of P let P′ = (h, pu)². This is an upright open square with side p in the box, in the corner opposite to that side. For the other three sides P′ is defined in the same way.

**P′ lies on P's side of the line of the chosen side.** The points beyond the lower left side satisfy cx + sy ≤ psc. In P′ we have cx + sy > (c + s)h = p(u² − u) = psc + p(u − 1)²/2 ≥ psc.

**Theorem 16.** Let k² + 1 squares, each with its own tilt, lie in the unit square. Choose one side of every square. Suppose that for any two of them the boxes are disjoint, or the box of one lies beyond the chosen side of the other. Then total ≤ k.

*Proof.* Replace every square P by P′. The new squares lie in the unit square and have the same sides. Two of them are disjoint: if the boxes are disjoint, this is clear. If the box of Q lies beyond the chosen side of P, then so does Q′, but P′ does not meet the points beyond this side. So we have k² + 1 upright squares, and Theorem 1 applies. ∎

For an upright square the box is the square itself, and P′ = P. With one tilted square this is Theorem 9 (a).

**Corollary 18.** Let all squares except one, P₀, satisfy the condition of Theorem 16 among themselves, and let P₀ itself be disjoint from the box of each of them or lie beyond its chosen side. Then total ≤ k + (2/3)(√2 − 1)/k.

*Proof.* Straighten the others and use Theorem 14. (If P₀ is upright, use Theorem 1.) ∎

## Corollary 17 (sizes)

**Corollary 17.** Let exactly one square be tilted. If 4/(u² + 1) ≤ kp ≤ (u² + 1)/2, then total ≤ k, whatever the neighbours do.

*Proof.* For K = kp ≤ √2 the proof of Theorem 14 gives E ≤ K − K²(u² + 1)/4, which is at most 0 for K ≥ 4/(u² + 1). For K > √2 it gives E ≤ K − (u² + 1)/2 ≤ 0. ∎

The range is not empty for tilts between about 28° and 62°. At 45° it is 4/3 ≤ kp ≤ 3/2.

## Lemma 19 (one corner per neighbour)

**Lemma 19.** Let P be a tilted open square and Q a convex open set disjoint from P. Then Q meets at most one of the four open corner triangles of P's box.

*Proof.* Let the box be [0, pu]² and V = (ps, 0) the vertex of P on its lower side.

*Two adjacent triangles.* Let A ∈ Q lie in the lower left triangle and B ∈ Q in the lower right one. Then A has x < ps and 0 < y < pc, and B has x > ps and 0 < y < ps. So the segment AB crosses the line x = ps at a height y with 0 < y < max(pc, ps) ≤ p. The point V + (0, y) has the coordinates ys and yc along the two sides of P that start in V. Both are between 0 and p, so it lies in P. But it also lies in Q. Contradiction. The other adjacent pairs follow by symmetry.

*Two opposite triangles,* say A in the lower left and B in the upper right one. The segment AB runs inside the open box and crosses the strip between the lines of the lower left and the upper right side. Within the strip the box consists of P, its boundary and the other two corner triangles. Since Q is open, we can move A a little, so that AB is not parallel to a side of P. So AB contains a point of P or of one of the other two open triangles. The first is impossible, and the second leads to the adjacent case. ∎

So if N squares are tilted, at least 5 − N corner triangles of each box are not met by another tilted square. This is useful for N ≤ 4.

## Theorem 20 (two, three or four tilted squares)

**Theorem 20.** If exactly N of the k² + 1 squares are tilted, then total ≤ k + C/k with

| N | C | k = 3 |
|---|---|---|
| 2 | 0.4 | 3.1334 |
| 3 | 0.453 | 3.1510 |
| 4 | 0.482 | 3.1607 |

The area alone gives √(k² + 1), which is 3.1623 for k = 3.

*Proof.* Units of 1/k as in Theorem 14: sizes K₁, …, K_N, tilts tⱼ, mⱼ = sin tⱼ cos tⱼ, uⱼ² = 1 + 2mⱼ, and total k² + E. Suppose E > C.

**Two bounds.** Each tilted square contains an upright one of side Kⱼ/uⱼ, so by Theorem 1

  (6) E ≤ ΣKⱼ(1 − 1/uⱼ).

As in (5), 2E ≤ 1 − Σ(Kⱼ − 1)² − (waste) − Σ(1 − d)², where the last sum is over the upright squares. Fix one box j. In a corner triangle that no other tilted square meets, Lemma 15 and the maximum of F give: the waste, together with the terms (1 − d)² of the upright squares that enter there, is at least half of the area of the triangle, that is Kⱼ²mⱼ/4. By Lemma 19 there are at least 5 − N such corners. So for every j

  2E ≤ 1 − Σᵢ(Kᵢ − 1)² − (5 − N)Kⱼ²mⱼ/4.

Take the mean over j. With α = (5 − N)/(8N),

  (7) E ≤ 1/2 − Σ[(Kⱼ − 1)²/2 + αKⱼ²mⱼ].

**The condition on the sizes.** For this step we need Kⱼ ≤ √2, as in the proof of Theorem 14. From E > C we get Σ(Kⱼ − 1)² < 1 − 2C. For N = 3 and 4 this gives Kⱼ < 1.31. For N = 2 it gives Kⱼ < 1.4473. At most one of them, say K₁, is above √2.

- If m₁ ≤ 0.48, then 2K₁m₁ < 1.39 < u₁ when m₁ = 0.48, and the same holds for smaller m₁, since u₁ − 2K₁m₁ is concave in m₁ and positive at m₁ = 0. So ab/(a + b) ≤ 1/2. Also 8b + ab < 12 for a² + b² ≤ 2.0947, where the maximum is below 11.8. So Lemma 15 applies, and the maximum of F is ab/4 as before.
- If m₁ > 0.48, replace P₁ by the square with the same centre and tilt and size √2. The new excess is E′ > 0.4 − (1.4473 − 1.4142) > 0.36. But the inequality for the box of this square gives E′ ≤ 1/2 − 0.1715/2 − 3·2·0.48/8 < 0.06. Contradiction.

**One variable.** Add μ times (6) to (7). For fixed uⱼ the right side is a quadratic polynomial in Kⱼ, and its maximum gives

  (1 + μ)E ≤ (1 − N)/2 + Σ (1 + μ − μ/uⱼ)²/(2(1 + 2αmⱼ)),  2mⱼ = uⱼ² − 1.

So E ≤ C follows from

  (8) (1 + μ − μ/u)² ≤ γ(1 + α(u² − 1)) for 1 ≤ u ≤ √2, with γ = 2((1 + μ)C − 1/2 + N/2)/N.

Multiply by u². Then (8) says Q(u) ≥ 0 for a polynomial of degree 4, and Q(u) = (u − u₀)²(Au² + 2Au₀u + B) + R₁u + R₀ with A = αγ:

| N | μ | u₀ | A | B | R₁ | R₀ | factor at 1 | rest at 1 |
|---|---|---|---|---|---|---|---|---|
| 2 | 0.36 | 1.25 | 0.19575 | −0.08377 | 0.00512 | 0.00129 | 0.601 | 0.00642 |
| 3 | 0.135 | 1.18 | 0.08412 | −0.01152 | 0.00283 | −0.00218 | 0.271 | 0.00065 |
| 4 | 0.046 | 1.14 | 0.03132 | −0.00125 | 0.00058 | −0.00049 | 0.101 | 0.00010 |

In each row the quadratic factor increases in u and is positive at u = 1, and the linear rest is positive at u = 1 and at u = 1.4143. ∎

**Remarks.** For N = 1 the same calculation gives Theorem 14 back. The waste at different boxes was not added up, because the corner triangles of two boxes can overlap. For N ≥ 5 this argument gives nothing beyond the area. Lemma 19, (7) and (8) were checked numerically with `code/several.py`.

## Theorem 21 (one tilted square, ten squares)

This part is only about k = 3. For k ≥ 4 the statement is false, see `OPEN.md`.

**Theorem 21.** If exactly one of ten squares is tilted and p is its side, then total ≤ 3 + max(0, p − 1/6). In particular total ≤ 3 for p ≤ 1/6.

The proof has three parts: Lemma 22 (the nine upright squares form a 3 × 3 pattern), Lemma 23 (the four squares around P), and a linear problem for all tilts. Lemma 23 is proved by hand. Lemma 22 and the linear problem use finite checks with exact rational arithmetic. With the hand proof of Lemma 22a in place of Lemma 22 the bound is 3 + max(0, p − 72/671), and 72/671 = 0.1073…. The case p ≤ 1/6, with all checks, is also proved in Lean (`F10.one_small_tilted`).

**Units** of 1/3: the big square is [0, 3]², P has side K = 3p and box half width Ku/2. Let S be the total of the nine upright squares, v = 9 − S, and E = S + K − 9 the excess. Suppose E > max(0, K − 1/2). Then v = K − E < K and v < 1/2, that is S > 17/2.

### Lemma 22 (pattern)

**Lemma 22.** If nine upright squares in [0, 3]² have total S > 17/2, then no four of them have pairwise disjoint x-projections, and no four have pairwise disjoint y-projections.

The constant 17/2 is best possible: sides 5/6, 5/6, 2/3, 2/3, 4/3, 7/6, 1, 1, 1 can be placed with the first four in a chain.

*Proof.* Only the x-projections are needed. They are nine intervals in [0, 3], and at almost every point the lengths of the intervals that contain it add up to at most 3. Let four of them be pairwise disjoint. We show that the total is at most 17/2.

Fix the order of the nine left ends. Up to names there are 126 orders, since the four disjoint intervals come in one order and the other five are numbered by their left ends. If a starts before e, then either a ends before e starts, or a contains the left end of e and all left ends between them. After some of these questions are answered, we have linear conditions: the order of the ends, the loads at the left ends, and Theorems 1 and 2 for the other five and for any eight intervals. In each case a nonnegative rational combination of them gives total ≤ 17/2. There are 5,577 cases. The program `small/chain_check.py` checks that the cases are complete and that every combination is correct, with exact fractions and the standard library only. The multipliers are in `small/certificates/chain.json.gz`. ∎

**Lemma 22a** (weaker, by hand). If nine upright squares in [0, 3]² have total S > 9 − 216/671 (= 8.678…), then no four of them have pairwise disjoint x-projections, and no four have pairwise disjoint y-projections.

*Proof.* Let v = 9 − S < 216/671 < 1/3. Suppose four squares with sides q₁, …, q₄ (the chain) have disjoint x-projections, and let D₁, …, D₅ be the other sides. All sides are above 1 − v. They are below 2, because otherwise ΣD² ≥ 4 + (S − 2)²/8 > 9. The chain has total s ≤ 3, so each qᵢ ≤ 3 − 3(1 − v) = 3v < 1. The other five have total T ≤ 6. So (3 − s) + (6 − T) = v.

For a ∈ [0, 1) take the vertical lines at a, a + 1, a + 2. Let mᵢ be the number of hits of square i. The load gives ΣmᵢDᵢ ≤ 9 for almost all a, that is

  (9) Σ(mᵢ − 1)Dᵢ ≤ v.

The three lines hit at most three chain squares. Let γ ≥ 1 be the number of missed chain squares, and M the number of hits of the other five. The means are 1 + (3 − s) for γ and T for M.

*Good offsets.* Call a good if γ = 1 and M = 6. The function (γ − 1) + (6 − M) has mean v. It is at least 1 at every offset that is not good, and never negative: if M = 6 + r with r ≥ 1, the other five contribute at least 1 + r to (9), since a square hit twice has side at least 1 and a missed one less than 1. So the missed chain squares have total at least 1 + r − v. One chain square is below 1, two have total at most 3 − 2(1 − v) = 1 + 2v < 2 − v, and all four at most 3. So r = 1 needs γ ≥ 3, r = 2 needs γ = 4, and r ≥ 3 is impossible. Hence the good offsets have measure at least 1 − v.

*Matching.* At a good offset one chain square i is missed, and one of the other squares, j, is hit twice; pick such a j. The rest of the other five contributes at least 0 to (9), so Dⱼ − qᵢ ≤ v. With εᵢ = 1 − qᵢ and δⱼ = Dⱼ − 1 ≥ 0 this says

  (10) εᵢ + δⱼ ≤ v.

Square i is missed on a set of measure εᵢ, and square j is hit twice on a set of measure δⱼ. Let ε₁ ≤ ε₂ ≤ ε₃ ≤ ε₄. For each j₀ = 0, 1, 2, 3 split the good offsets into those with i ≤ j₀ and those with i > j₀. In the second case δⱼ ≤ v − ε at index j₀ + 1, for at most five squares j. So

  1 − v ≤ Σ_{i ≤ j₀} εᵢ + 5(v − ε_{j₀+1}).

Take these four inequalities with the weights 216/671, 180/671, 150/671, 125/671, which add up to 1. Then every εᵢ gets the coefficient −625/671. Since Σεᵢ = 4 − s ≥ 1, we get 1 − v ≤ 5v − 625/671, that is v ≥ 216/671. Contradiction. For y exchange the axes. ∎

**The pattern.** Let S > 17/2. Say that a square is left of another one if their x-projections are disjoint in this order, and define "below" with y. Let the column of a square be the length of the longest chain "left of" that ends with it, and the row the same with "below". By Lemma 22 both are in {1, 2, 3}. Two squares in the same column are not separated in x, so they are separated in y. So a column has at most three squares, hence exactly three, and the same holds for rows. Two squares cannot have the same row and column. So the nine squares fill a 3 × 3 table (i, j), i, j ∈ {0, 1, 2}. In a row the squares are separated in x and ordered by the column, and in a column they are separated in y and ordered by the row. For the squares (i, j) and (i + 1, j + 1) we have right(i, j) ≤ left(i + 1, j + 1) or top(i, j) ≤ bottom(i + 1, j + 1), since the opposite order contradicts the table. In the same way right(i + 1, j) ≤ left(i, j + 1) or top(i, j + 1) ≤ bottom(i + 1, j).

### Lemma 23 (the four squares around P)

Say that an upright square Q has the role LL if it lies to the left of P's box, or below it, or beyond the lower left side of P. The roles LR (right, below, lower right), UL (left, above, upper left) and UR (right, above, upper right) are defined in the same way.

**Lemma 23.** Suppose the nine upright squares form the 3 × 3 table and E > 0. Then there are r, c ∈ {0, 1, 2, 3} such that (r − 1, c − 1) has the role LL, (r − 1, c) the role LR, (r, c − 1) the role UL and (r, c) the role UR, as far as these squares exist.

*Proof.* If Q is not to the left, to the right, below or above the box, then it enters the box, and it lies beyond one side of P. Then call Q an LL-, LR-, UL- or UR-square. Its *depths* r (in x) and g (in y) are those of its inner vertex, measured from the corner of the box. For LL and UR we have r/(Ks) + g/(Kc) ≤ 1, for LR and UL r/(Kc) + g/(Ks) ≤ 1, and r, g > 0.

Call a square *low* if it is below the box or an LL- or LR-square, and *high* if it is above the box or a UL- or UR-square.

*No row contains a low and a high square.* Two squares of one row have y-projections that overlap, and neighbours in a row have a gap below K: the three rows have total at most 3 each, so a gap is at most v = K − E.

- One of them is above or below the box: a low square has its top below the top of the box, and a high square has its bottom above the bottom of the box. So the y-projections are disjoint.
- LL and UL: the first one has its top below height Kc, the second one its bottom above Ku − Ks = Kc. In the same way LR and UR are separated by the height Ks.
- LL and UR, with depths r, g and r′, g′: the y-projections overlap, so g + g′ > Ku. Then r + r′ < Ks(2 − u/c). So LL is on the left, and the gap is Ku − r − r′ > K(u − 2s + su/c) = K/c ≥ K. So they are not neighbours, and a third square Q of the row lies between them, strictly within the x-range of the box. By the first two points Q is not above or below the box, and it is not a UL- or LR-square. So it is an LL- or a UR-square, and it forms with one of the two a pair of neighbours that was just excluded.
- UL and LR: the same with c and s exchanged; the gap is above K/s.

So every row is low (it contains a low square), high, or neither. *There is an r such that row r − 1 is not high and row r is not low,* as far as these rows exist: take the smallest r such that row r is not low, or r = 3 if all rows are low. Then r = 0, or row r − 1 is low and hence not high.

Everything holds for columns too, with "left" (to the left of the box, LL, UL) and "right". So there is a c such that column c − 1 is not right and column c is not left. Now look at the square (r − 1, c − 1). It is not high and not right. So it is to the left of the box, or below it, or an LL-square, and this is the role LL. The other three squares are treated in the same way. ∎

The lemma and its proof hold for k × k tables with any k.

### The linear problem

Fix r and c as in Lemma 23. For the square to the lower left the role LL means one of three linear conditions, and similarly for the others. If c = 0, then P's center has distance at least Ku/2 from the left wall, and so on. Write D = 1 + K·u, left(i, j) = j + K·x, bottom(i, j) = i + K·y, z = (c, r) + K·(position of P). Then all the conditions above are linear in these unknowns, K drops out. We show E ≤ 0, which contradicts E > 0. This becomes

  1 + Σu ≤ 0.

For a fixed crossing and a fixed choice in every "or" this is a linear program whose coefficients depend only on t. By rotation and reflection it is enough to take 0 < t ≤ 45° and the crossings (0, 0), (0, 1), (0, 2), (1, 1), written (r, c).

With q = tan(t/2) we have c = (1 − q²)/(1 + q²), s = 2q/(1 + q²). For each case the folder `small/certificates` has nonnegative multipliers N(q)/D(q), polynomials with rational coefficients, that combine the conditions to 1 + Σu ≤ 0 on a whole interval of q. The crossing (1, 1) needs between 629 and 865 cases on each of 12 intervals, the others at most 7. The program `small/check.py` rebuilds the conditions, checks that the cases are complete, checks the polynomial identities, and proves the signs by Sturm sequences, all with exact fractions and the Python standard library only. The intervals cover 0 < q ≤ 29/70, and 29/70 > √2 − 1 = tan 22.5°. ∎

The Lean proof uses other certificates, which are smaller: one case distinction for all tilts, with 743 cases at the crossing (1, 1) and 21 cases at the other three. Within a case, q may be cut into intervals or split by the sign of a polynomial. The largest coefficient has two digits. They are in `small/certificates/tree_*.json.gz`.

K drops out, so the check is the same for every K, and whenever the nine upright squares form a 3 × 3 table, the total is at most 3. For S ≤ 17/2 they need not form one. Then E = S + K − 9 ≤ K − 1/2.

Larger p is settled by Theorem 37, which uses this linear problem for the table.

At the crossing (1, 1) the maximum of 1 + Σu is about −0.85·t³ for small t. So the inequality is strict but very tight.

# Waste at the walls: many tilted squares

The results so far are about few tilted squares. Those below are about many. The idea: walls are upright, so a tilted square leaves a gap at every wall.

## Theorem 24 (waste at the walls)

**Theorem 24.** Let J upright squares with sides of sum S < 2 and N tilted squares lie in the unit square, without overlap. Let every tilt satisfy sin t cos t ≥ μ > 0, 0 < t < 90°, and put w = (2 − S)/(N/μ + 4). Suppose no square comes within less than w of two opposite walls. Then

  (11) sum of the areas ≤ 1 − μ(2 − S)²/(N + 4μ).

*Proof.* Look at the strip of width w along one wall, and at the line at distance y from the wall, 0 < y < w. A tilted square has a chord of length at most y(tan t + cot t) = y/(sin t cos t) ≤ y/μ on it, because its lowest vertex has distance at least 0 from the wall. An upright square has a chord d. Let n′ be the number of tilted squares that meet the strip and S′ the sum of the sides of the upright ones that do. Then the area left empty in the strip is at least

  ∫₀ʷ (1 − S′ − n′y/μ) dy = w(1 − S′) − w²n′/(2μ).

Add the four walls. By assumption each square is counted at most twice. The four strips overlap only in four squares of area w². So at least

  w(4 − 2S) − w²N/μ − 4w² = w(4 − 2S) − w²(N/μ + 4)

is empty, and with the given w this is (2 − S)²/(N/μ + 4). ∎

*If b tilted squares come close to two opposite walls,* they are counted up to four times, and the empty area is still at least the above minus bw²/μ, that is (2 − S)²·(μ/(N + 4μ))·(1 − b/(N + 4μ)).

## Theorem 25 (no upright square, or one)

**Theorem 25.** Let k ≥ 3 and let k² + 1 squares lie in the unit square.

- (a) If all of them have sin t cos t ≥ (k² + 1)/(4k²), then total ≤ k.
- (b) If one is upright and all others have sin t cos t ≥ k/(4(k − 1)), then total ≤ k.

For k = 3 the conditions are sin 2t ≥ 5/9 and sin 2t ≥ 3/4, that is tilts between 16.9° and 73.1° in (a) and between 24.3° and 65.7° in (b). **So ten squares with total above 3 cannot all be tilted by more than 16.9° against the walls.**

*Proof.* Put n = k² + 1 and suppose total > k. By the area remark after Proposition 10 all sides are below 2/k.

*No square is near two opposite walls (k ≥ 4).* Such a square has a box of side at least 1 − 2w, so d ≥ (1 − 2w)/√2. Since w ≤ 2μ/(k² + 4μ) ≤ 1/(k² + 2) ≤ 1/18, this is above 0.62 > 2/k.

*(a)* Here S = 0, so (11) gives total² ≤ n(1 − 4μ/(n + 4μ)) = n²/(n + 4μ). This is at most k² if 4μk² ≥ n² − nk² = n.

*(b)* Let S be the side of the upright square, N = k². By (11) and Cauchy's inequality total ≤ S + k√(1 − S² − W) with W = μ(2 − S)²/(k² + 4μ). This is at most k if k²W ≥ k² − k²S² − (k − S)² = 2kS − nS². The largest value of (2kS − nS²)/(2 − S)² for 0 ≤ S < 2 is taken at S = 2k/(2n − k) and equals k²/(4(n − k)). So k²μ/(k² + 4μ) ≥ k²/(4(n − k)) is enough, that is μ ≥ k²/(4(n − k − 1)) = k/(4(k − 1)).

*k = 3.* Let b squares be near two opposite walls. For b = 0 the proof above works. In (a) w ≤ 1/12, so such a square has d ≥ 0.589, and in (b) w ≤ 1/11 and d ≥ 0.578. An upright one would have d ≥ 9/11 > 2/3. For b ≥ 2 the total is at most d₁ + d₂ + √(8(1 − d₁² − d₂²)), which decreases in both sides above 1/√10, so it is at most 1.156 + √(8·0.332) < 2.79. For b = 1 the empty area is at least 0.09 in (a), and in (b), where S < 2/3, at least (4/3)²·(3/84)·(1 − 1/9) > 0.05. So the total is at most d + 3√(1 − d² − 0.05) ≤ 0.578 + 3√0.616 < 2.94. ∎

## Theorem 26 (waste where tilted squares meet others)

For a square with tilt t against the walls put m = |sin t cos t|. So m = 0 for an upright square and m = 1/2 at 45°, and u² = 1 + 2m.

**Theorem 26.** Let any n squares lie in the unit square without overlap, with sides dⱼ and tilts of any size. Then

  (13) Σ dⱼ²(1 + mⱼ/n) ≤ 1.

*Step 1: the gap between two squares.* Let U lie above Q, with tilts of absolute value α and β in [0°, 45°]. Let z(x) ≥ 0 be the vertical gap between them on the lines x that meet both. *If X is a set of such lines with measure ℓ, then the integral of z over X is at least |m_Q − m_U|·ℓ²/2.*

Let α < β; the other case is the same upside down. The lower boundary of U is convex and the upper boundary of Q concave, so z is convex. After a reflection the upper boundary of Q has the slopes tan β on the left and −cot β on the right. The lower boundary of U has the slopes −cot α, tan α if the two tilts have the same direction, and −tan α, cot α otherwise. So the slope of z takes these values:

- same direction: −(tan β − tan α) = −A, −(cot α + tan β), −(cot α − cot β), and cot β + tan α = B. The second and the third are at most −A, since cot α − cot β = sin(β − α)/(sin α sin β) ≥ sin(β − α)/(cos α cos β).
- opposite directions: −(tan β + tan α) = −A, cot β − tan α = B, cot α − tan β and cot α + cot β. The last two are at least B, since tan + cot decreases up to 45°.

So the lines with z < y have measure at most y/A + y/B = y/κ. Here A + B = 1/(sin β cos β), and

  κ = sin(β ∓ α) cos(β ∓ α)/cos² α ≥ sin(β − α) cos(β + α) = sin β cos β − sin α cos α,

with − for the same and + for opposite directions. Hence the integral of z over X is at least ∫(ℓ − y/κ)⁺ dy = κℓ²/2. This also holds if U is the upper wall, with α = 0, or if Q is the lower wall.

*Step 2: counting pairs.* Look at vertical lines. Call two of the n + 2 objects (the squares, the lower and the upper wall) *neighbours* if they are next to each other on a set of lines of positive measure ℓ. The gaps of different pairs are disjoint empty sets. Draw a vertical segment for every pair of neighbours. This gives a planar graph without double edges, since we draw one segment for each pair, even if its lines do not form an interval.

*Step 3: levels.* For 0 ≤ λ < 1/2 let C(λ) be the union of the squares with m > λ, and a(λ), b(λ) the measures of its projections on the x- and the y-axis. Consider the pairs of neighbours with m ≤ λ for one and m > λ for the other. They form a bipartite planar graph with at most n + 2 vertices, so there are at most 2(n + 2) − 4 = 2n of them. A line that meets C(λ) starts and ends at a wall, so it contains at least two such pairs. So their measures ℓ add up to at least 2a(λ), and Σℓ² ≥ (2a(λ))²/(2n).

By step 1 the empty area W is at least Σ|m_Q − m_U|ℓ²/2 over all pairs. Since |m_Q − m_U| is the measure of the levels λ that separate the pair,

  W ≥ ∫ (2a(λ))²/(4n) dλ = (1/n)∫ a(λ)² dλ.

The same holds with b(λ) for horizontal lines. Take the mean of the two: (a² + b²)/2 ≥ ab ≥ area of C(λ). So W ≥ (1/n)∫ area C(λ) dλ = (1/n)Σ mⱼdⱼ². ∎

This holds for every n and does not use the wanted bound k. Unlike Theorem 24 it also works if upright squares cover the walls.

**Corollary 26a (all packings of ten squares).** Ten squares in the unit square, with any tilts, have total at most **3.1541**. The area alone gives 3.1623.

*Proof.* Every square contains an upright one of side dⱼ/uⱼ, so total ≤ 3 + Σdⱼ(1 − 1/uⱼ) by Theorem 1. Let ω = 0.055. Take 1 − ω times total = Σdⱼ and ω times this inequality:

  total ≤ 3ω + Σ dⱼ(1 − ω/uⱼ) ≤ 3ω + √(Σ (1 − ω/uⱼ)²/(1 + mⱼ/10)),

by Cauchy's inequality and (13). It remains to see (1 − ω/u)² ≤ G(1 + (u² − 1)/20) for 1 ≤ u ≤ √2 with G = (3.1541 − 3ω)²/10 = 0.89347…. After multiplication by u² this says Q(u) ≥ 0 for

  Q(u) = Gu²(1 + (u² − 1)/20) − (u − ω)² = (u − 1.052)²(0.04467u² + 0.09399u − 0.00288) − 0.000083u + 0.000163.

(The coefficients are rounded.) The quadratic factor increases and is 0.1358 at u = 1. The linear rest is above 0.000079 at u = 1 and above 0.000045 at u = √2. ∎

**Corollary 26b (the smallest square).** If ten squares have total above 3, then the smallest side is at most 1/(3 + √(1/2)) = 0.26976, and the total is at most **3.1516**.

*Proof.* Ten squares of side d fit into the unit square only if d ≤ 1/s(10), and s(10) = 3 + √(1/2) by a theorem of Stromquist (*Packing 10 or 11 unit squares in a square*, Electronic Journal of Combinatorics 10 (2003), R8). Ten squares with sides at least d contain ten squares of side d. This proves the first claim, for any total. Now let d₁ be the smallest side and y = 3d₁√(1 + m₁/10) ≤ 0.8093·√1.05 < 0.8293. In the proof of Corollary 26a apply Cauchy's inequality only to the other nine squares:

  3·total ≤ 9ω + √G·(y + 3√(9 − y²)).

The right side increases in y for y ≤ 3/√10 = 0.948…. At y = 0.8293 it is below 0.495 + 0.94524·9.4786 < 9.4547, so total < 3.1516. ∎

## Theorem 27 (parallel squares)

**Theorem 27.** Let all k² + 1 squares have the same tilt t.

- (a) total ≤ k/cos t.
- (b) If sin t = j/k or cos t = j/k for an integer j, 0 < j < k, then total ≤ k.

*Proof.* Take lines parallel to a side of the squares, at distance σ from each other. The unit square's chords ℓ(x), as a function of the position x, are the convolution of two uniform densities on intervals of lengths c = cos t and s = sin t. So if c/σ or s/σ is an integer, the sum of ℓ over the lines is the same for every offset, namely 1/σ, the area divided by σ. Put z = 1/σ.

A square that is hit m times satisfies d ≤ md − (m − 1)σ, as in Theorem 1. So for each offset with M hits, total ≤ z − (M − n)/z with n = k² + 1. The mean of M is y = z·total, so some offset has M ≥ ⌈y⌉, and

  y + ⌈y⌉ ≤ z² + n.

If y > k², then ⌈y⌉ ≥ k² + 1 = n, so y ≤ z². Hence y ≤ max(k², z²), that is

  (12) total ≤ max(z, k²/z), if zc or zs is a positive integer.

(a) z = k/c. (b) z = k. ∎

For ten parallel squares, (a) for t ≤ 16.9° and Theorem 25 for the rest give total ≤ 3/cos 16.9° < 3.136 for every common tilt. Theorem 52 improves this to **total ≤ 3 for every common tilt**.

**Corollary 27a.** If all tilts differ from t by at most η, then total ≤ (cos η + sin η)·B, where B is any bound for k² + 1 squares of tilt t. (Every square contains one of tilt t whose side is smaller by at most this factor.) For t = 0, B = k. So a total above k needs a square whose tilt t′ has cos t′ + sin t′ ≥ total/k.

## Theorem 28 (straightening with loss)

This extends Theorem 16 to squares whose box is entered at two adjacent corners.

Let P be a square with tilt t, 0 ≤ t < 90°, and box [0, pu]². Let q = 2pu/(u² + 1). *The box contains an upright square of side q that has no point beyond the lower left or the upper left side of P.* Put its left side at x₀ = pu − q. On this line the points beyond the two sides leave free a segment of length x₀(c/s + s/c) = x₀/(sc) = q, since q(1 + sc) = pu. To the right the segment only grows. (Here x₀ ≤ min(ps, pc), as uc ≤ 1 + sc.) The loss is p − q = p(u − 1)²/(u² + 1), as in Theorem 11.

**Theorem 28.** Choose for every square one of three options and set

- one side: R(P) = box, P′ as in Theorem 16, loss 0;
- two adjacent sides: R(P) = box, P′ the square above, loss p(u − 1)²/(u² + 1);
- all sides: R(P) = P, P′ the upright square of side p/u in P, loss p(1 − 1/u).

Suppose that for any two squares P, Q the sets R(P), R(Q) are disjoint, or R(Q) lies beyond a chosen side of P and P has one of the first two options, or the same with P and Q exchanged. Then total ≤ k + the sum of the losses.

*Proof.* P′ ⊂ R(P), and P′ has no point beyond a chosen side in the first two options. So the squares P′ do not overlap, and Theorem 1 applies. ∎

For two squares that both have the third option there is nothing to check.

## Theorem 29 (a better centre)

In the proofs of Theorems 14 and 20 all sides are compared with 1/k: the sum Σ(kd − 1)² appears. But if the total is close to k, then k² + 1 squares have the mean side k/(k² + 1), a little less than 1/k. It is better to compare with e/k for some e < 1.

**Theorem 29.** Ten squares in the unit square with exactly N tilted ones have total at most

| N | 2 | 3 |
|---|---|---|
| total | **3.1290** | **3.1468** |

(Theorem 20 gave 3.1334 and 3.1510.) One tilted square is treated in Theorem 37.

*Proof.* Units of 1/3, total 9 + E, notation as in Theorems 14 and 20. For every e > 0

  (14) Σ(d − e)² = Σd² − 2e(9 + E) + 10e² = 9 − 18e + 10e² − 2eE − W,

with the sum over all ten squares and W the empty area. In Lemma 15 and the maximum of F replace the unit 1/3 by e/3. Then they say: if K ≤ √2·e, then at a corner of the box that no other tilted square meets, the empty area of the triangle and the terms (e − d)² of the entering squares add up to at least a quarter of ab, that is K²m/4, with m = sin t cos t. The proof is unchanged, since only the ratios of lengths matter.

As in Theorem 20, the mean over the boxes gives

  2eE ≤ 9 − 18e + 10e² − Σ[(Kⱼ − e)² + 2αKⱼ²mⱼ], α = (5 − N)/(8N),

if all Kⱼ ≤ √2·e. Add μ times (6), and take the maximum over each Kⱼ:

  (2e + μ)E ≤ 9 − 18e + (10 − N)e² + Σ (2e + μ − μ/uⱼ)²/(4(1 + α(uⱼ² − 1))).

So E ≤ C follows from (2e + μ − μ/u)² ≤ 4γ(1 + α(u² − 1)), γ = ((2e + μ)C − 9 + 18e − (10 − N)e²)/N. After multiplication by u² this is Q(u) ≥ 0 with Q(u) = (u − u₀)²(Au² + 2Au₀u + B) + R₁u + R₀:

| N | C | e | μ | u₀ | A | B | R₁ | R₀ | factor at 1 | rest at 1 and √2 |
|---|---|---|---|---|---|---|---|---|---|---|
| 2 | 0.3870 | 0.944 | 0.70 | 1.26 | 0.69918 | −0.33795 | −0.02566 | 0.04653 | 2.12 | 0.0208, 0.0102 |
| 3 | 0.4402 | 0.948 | 0.26 | 1.185 | 0.30246 | −0.04710 | 0.00289 | −0.00145 | 0.97 | 0.0014, 0.0026 |

*The sizes.* By (14) every |Kⱼ − e| is at most √(9 − 18e + 10e² − 2eC). For N = 3 this is 0.298, so Kⱼ < 1.25 < √2·e. For N = 2 it is 0.4345, so Kⱼ < 1.3785, while √2·e = 1.3350, and at most one of them, say K₁, is larger. In units of e/3 it is below 1.4603.

- If m₁ ≤ 0.475, Lemma 15 and the maximum of F still apply: ab/(a + b) ≤ 1.4603·m₁/u₁ < 0.498 in these units, and 8b + ab < 11.9 for a² + b² ≤ 2.1325.
- If m₁ > 0.475, replace P₁ by the square of size √2·e with the same centre and tilt. The new excess is E′ > 0.387 − 0.0436 > 0.343. But the inequality for its box, with three free corners, gives 2eE′ ≤ 0.9194 − 0.391² − 3·1.782·0.475/4 < 0.133. Contradiction. ∎

The same change of the centre gives nothing new for (13), because Cauchy's inequality for all ten sides already uses the best centre. The same change works for every k, but it helps most for small k.

## Theorem 30 (a tiny square forces the 3 × 3 pattern)

**Theorem 30.** Let ten squares with any tilts have total above 3, and let the smallest side be at most 0.007. Then the upright squares of side d/u inside the other nine form a 3 × 3 table as after Lemma 22.

*Proof.* Units of 1/3. Let x ≤ 0.021 be the smallest side and K₁, …, K₉ the others, ΣKᵢ = 9 − y. Then 0 ≤ y < x, the first by the areas. Theorem 26 for the nine squares says ΣKᵢ²(1 + mᵢ/9) ≤ 9. So

  Σ(1 − Kᵢ)² = 9 − 2(9 − y) + ΣKᵢ² ≤ 2y − ΣKᵢ²mᵢ/9.

Hence Kᵢ ≥ 1 − √(2x) > 0.795 and ΣKᵢ²mᵢ ≤ 18x. Since 1 − 1/u ≤ m, the nine upright squares have total at least

  9 − y − ΣKᵢmᵢ ≥ 9 − x − 18x/0.795 > 9 − 0.021 − 0.476 > 17/2,

and Lemma 22 applies. ∎

So near a packing of nine squares there is no other arrangement than the grid, whatever the tilts are. The next question is whether nine squares that are tilted a little can make more room for the tenth one than they lose. In first order they cannot (numerically, see `OPEN.md`).

## Theorem 32 (counting lines, any number of tilted squares)

This is Theorem 6 for N tilted squares.

**Theorem 32.** Let exactly N of k² + 1 squares be tilted, with sides p₁, …, p_N, and total = k + ε. Put V = k(Σpⱼ − ε). For an offset a let X(a) be k times the sum of all chords that the k vertical lines x = a + j/k cut out of the tilted squares. Then the mean of ⌈X(a) − V⌉ over a is at most V − N + 1. The same holds for horizontal lines.

*Proof.* Units of 1/k. The n′ = k² + 1 − N upright squares have total k² − V. For an offset with M hits and empty length R ≥ X(a), inequality (1) gives k² − V ≤ k² − R − (M − n′), so M − n′ ≤ V − X(a). As M is an integer, M − n′ ≤ −⌈X(a) − V⌉. The mean of M is k² − V, and k² − V − n′ = N − 1 − V. ∎

Consider one square with K = kp and m = sin t cos t. On a line at distance ξ from an end of its box the chord is ξ/m, up to the longest chord. So the chords above y belong to an interval of lines of length Ku − 2my. If this is at most 1, they have different offsets. So for every y ≥ 0 below the longest chord the offsets with Xⱼ > y have measure at least min(1, Kⱼuⱼ − 2mⱼy).

**Corollary 32a (two tilted squares).** Let N = 2, V < 2 and V − 1 ≤ z ≤ 1, with z and V − z below the longest chords of the two squares. Then

  min(1, K₁u₁ − 2m₁z) + min(1, K₂u₂ − 2m₂(V − z)) ≤ V.

*Proof.* Let A be the set of offsets with X₁ > z and B the set with X₂ > V − z. Then ⌈X − V⌉ ≥ [A] + [B] − 1. On both sets X > V, so the left side is at least 1. On exactly one of them X > min(z, V − z) ≥ V − 1, so it is at least 0. On none of them X − V ≥ −V > −2, so it is at least −1. Take the mean and use Theorem 32. ∎

## Theorem 34 (a crowded line)

A short argument by hand for any k, any number of tilted squares and any positions. It says where a counterexample must have small squares.

Units of 1/k, so the big square has side k. A tilted square has side K, u = cos t + sin t and m = sin t cos t = (u² − 1)/2. The chords of it longer than y belong to an interval of vertical lines of length Ku − 2my. For y = K/(u + 1) this length is Ku − K(u − 1) = K. So

  *(17) the vertical lines that meet the square in a chord longer than K/(u + 1) form an interval of length exactly K.*

Say that a line *counts* a tilted square if it is in this interval, and that it counts an upright square if it meets its interior. Then every square is counted by an interval of lines whose length is its side. Call q = K/(u + 1) the *reduced side* of a tilted square, and q = K that of an upright one. For a tilted square K/(1 + √2) ≤ q < K/2.

**Theorem 34.** If total > k in the original units, then some vertical line counts at least k + 1 squares, and the reduced sides of these squares add up to at most k, and to less than k if one of them is tilted. The same holds for horizontal lines.

*Proof.* Let N(x) be the number of squares that the line x counts. By (17) ∫N(x)dx is the sum of the sides, which is above k². The big square has width k, so N(x) > k for some x, and N(x) is an integer. The line can be chosen away from the finitely many ends of intervals. The chords of the counted squares are disjoint and lie in a segment of length k. The chord of an upright square is its side, and the chord of a tilted one is longer than q. So the q add up to at most k, and to less than k if a tilted square is among them. ∎

**Corollary 34a (nearly equal upright squares).** Let no vertical line meet two tilted squares. Let every upright square have side at least 1 − ε, with ε < 1/(k + 1) and ε ≤ Kⱼ/(k(uⱼ + 1)) for every tilted square. Then total ≤ k in the original units.

*Proof.* Otherwise take the line of Theorem 34. With k + 1 upright squares the sum is at least (k + 1)(1 − ε) > k. With k upright squares and one tilted one it is at least k − kε + q ≥ k. ∎

For k ≥ 4 there are counterexamples with one tilted square (`small/seventeen.py`). By Corollary 34a they must use upright squares of clearly different sizes.

**Corollary 34b (one tilted square, both directions).** Let P be the only tilted square and total > k in the original units. Suppose no vertical and no horizontal line meets more than k upright squares. Then there are k upright squares on a vertical line through P and k upright squares on a horizontal line through P, each group with total less than k − q. The two groups have at most one square in common. If they have none, then the other k² − 2k upright squares have total more than

  k² − 2k − K(u − 1)/(u + 1).

*Proof.* The lines of Theorem 34 count P and k upright squares. A square that meets both lines in its interior contains their common point, and only one square can. For disjoint groups the others have total more than k² − K − 2(k − q), and K − 2q = K(u − 1)/(u + 1). ∎

For k = 3 the others are three squares, and for small tilts their mean side is almost at least 1. So around P there is a cross of light squares, and the remaining three are nearly full.

**What is left for k = 3.** A counterexample has a vertical line that counts four squares: a tilted and b upright ones with a + b ≥ 4. The case a = 0 is the chain of Lemma 22. The theorem alone cannot finish the problem, since it also holds for k ≥ 4, where counterexamples exist.

## Theorem 35 (chains of four)

By hand, for ten squares with any tilts. This argument really uses k = 3.

Units of 1/3, so the big square has side 3. A *chain* is a set of squares whose projections on one of the two axes have pairwise disjoint interiors. The projection of a square is at least as long as its side. So the sides in a chain add up to at most 3.

**Theorem 35.** Ten squares have total at most 3 (in the original units) in each of these cases:

- (a) five of them form a chain;
- (b) there are two chains of four without a common square;
- (c) there are three chains of four, any two of them have exactly one square in common, and it is the same square for all three;
- (d) there are three chains of four, any two of them have exactly one square in common, and these are three different squares.

The chains may belong to the same axis or to different ones.

*Proof.* Let xᵢ be the sides and T their sum. The areas give Σxᵢ² ≤ 9. For any numbers λᵢ with Σλᵢ² = 9 we get Σλᵢxᵢ ≤ (Σλᵢ² + Σxᵢ²)/2 ≤ 9.

(a) Take λ = 3/5 on the chain and 6/5 on the other five: 5·9/25 + 5·36/25 = 9. Then (6/5)T = Σλᵢxᵢ + (3/5)·(sum of the chain) ≤ 9 + 9/5, so T ≤ 9.

(b) Take λ = 3/4 on the eight squares of the chains and 3/2 on the other two: 8·9/16 + 2·9/4 = 9. Then (3/2)T = Σλᵢxᵢ + (3/4)·(sums of both chains) ≤ 9 + 9/2, so T ≤ 9.

(c) The chains contain 1 + 3·3 = 10 squares, that is all of them. The common square is counted three times, so T ≤ 3 + 3 + 3 = 9.

(d) The chains contain 3 + 3·2 = 9 squares. Take λ = 1/2 on the three common squares, 1 on the other six and 3/2 on the tenth: 3/4 + 6 + 9/4 = 9. Then (3/2)T = Σλᵢxᵢ + (1/2)·(sums of the three chains) ≤ 9 + 9/2, so T ≤ 9. ∎

*With waste.* If the squares leave an area W of the big square empty, the same proof gives T ≤ 9 − 5W/12 in case (a) and T ≤ 9 − W/3 in cases (b) and (d).

*Why this needs k = 3.* For k = 4 the same estimate for a chain of six, or for two disjoint chains of five, only needs area 15.76 or 15.54, which is less than 16. So it gives no contradiction there.

**Corollary 35a.** In a counterexample with ten squares, on each axis at most four projections are pairwise disjoint, and so at most four vertical lines (and at most four horizontal lines) are enough to meet all ten squares. Any two chains of four have a common square.

*Proof.* The first part is (a), with the known fact that for finitely many intervals the smallest number of points that meet all of them is the largest number of pairwise disjoint ones. The second part is (b). ∎

**Corollary 35b (one tilted square).** Let a counterexample have exactly one tilted square P with side p. Suppose some vertical line and some horizontal line each meet four upright squares. Then these two groups have exactly one square in common, and

  0.1885 < p < 0.5893.

*Proof.* Four disjoint upright squares on a vertical line have disjoint projections on the y-axis, so both groups are chains. By (b) they have a common square, and only one square contains the common point of the lines. Let e be its side and K = 3p. For K ≥ 9/5 the areas alone give a total of at most 3, since the nine others have total at most 3√(9 − K²) ≤ 9 − K. So let K < 9/5. Let S₁, S₂ ≤ 3 be the totals of the groups. Together they contain seven squares with total S₁ + S₂ − e, and the other two upright squares have total more than R = 9 − K − S₁ − S₂ + e > 0. So the area is more than

  F(e, S₁, S₂) = e² + (S₁ − e)²/3 + (S₂ − e)²/3 + R²/2 + K².

F is convex. At the point S₁ = S₂ = 3, e = 3(1 + K)/13 its derivative in e is 0, and its derivatives in S₁ and S₂ are 2(3 − e)/3 − (3 − K + e) = K − 1 − 5e/3 = (8K − 18)/13 < 0. So this point gives the minimum over all S₁, S₂ ≤ 3. Its value is 6 + (3 − K)²/2 + K² − 3(1 + K)²/26. As the area is at most 9, (1 − K)² < (1 + K)²/13, that is 0.5657 < K < 1.7677. ∎

So with one tilted square Theorem 34 leaves three cases: two crossing groups of four upright squares as in Corollary 35b, or P in one of the two groups, or P in both.

`code/chains.py` lists all ways in which up to three chains of four can overlap and computes the largest total that the areas allow. The cases with at most 9 are exactly those that contain (b), (c) or (d). This list is numerical and is not needed for the proof.

## Theorem 36 (grid points)

By hand. Units of 1/k, the big square is [0, k]², and there are n = k² + 1 squares.

**Hits.** Take offsets a, b in (0, 1), the k vertical lines x = a + i and the k horizontal lines y = b + j, i, j = 0, …, k − 1. They cross in k² *grid points*. We leave out the finitely many offsets for which a line runs along an end of one of the intervals below. For an upright square let m be the number of vertical lines and m′ the number of horizontal lines that meet its interior. For a tilted square with side K use its upright copy Q, which has the same centre and the same side. By (17) in Theorem 34 the vertical lines that meet the interior of Q are the ones that this theorem counts.

Let M(a) = Σm and M′(b) = Σm′. The mean of m over a is the side, so the mean of M is the total T, and so is the mean of M′. Both m and m′ are the side rounded down or up. So m − 1 and m′ − 1 never have opposite signs:

  *(18) (m − 1)(m′ − 1) ≥ 0 for every square.*

A square contains (with Q in place of a tilted one) exactly m·m′ grid points. Let G = Σm·m′. Adding (18) over all squares gives

  *(19) M(a) + M′(b) ≤ n + G.*

**A short proof for upright squares.** If all squares are upright, then every grid point is in at most one of them, so G ≤ k² and M(a) + M′(b) ≤ 2k² + 1. So M(a) ≤ k² for almost all a, or M′(b) ≤ k² for almost all b. The mean gives T ≤ k², that is total ≤ k. ∎

**Theorem 36.** Let k = 3, let exactly one of ten squares be tilted, let its side be p ≤ 1/3, and let the total be above 3. Then there are offsets a, b such that

- every one of the nine grid points is in an upright square, and one of them, g, is also in Q but not in the interior of P;
- each of the nine upright squares has (m, m′) equal to (1, 1), (1, 0), (0, 1), (1, 2) or (2, 1);
- there are as many squares of type (1, 0) as of type (1, 2), as many of type (0, 1) as of type (2, 1), and at least one square is not of type (1, 1).

*Proof.* As T > 9 and M, M′ are integers, there are a, b with M(a) ≥ 10 and M′(b) ≥ 10. For P we have K = 3p ≤ 1, so m, m′ ≤ 1 and Q contains at most one grid point. So G ≤ 10, and (19) gives 20 ≤ 10 + G ≤ 20. So there is equality everywhere: M(a) = M′(b) = 10, G = 10, and (18) is an equality for every square. So all nine grid points are in upright squares and Q contains one of them. This one is not in the interior of P, since P and the upright squares are disjoint. For P itself m = m′ = 1.

For every upright square m = 1 or m′ = 1. If m = 1, then m′ ≤ 2: with m = 1 the side is below 2. The same holds with m and m′ exchanged. The sum of m over the nine upright squares is 10 − 1 = 9, so the squares with m = 0 are as many as those with m = 2. The same holds for m′.

Suppose all nine have type (1, 1). Then each contains exactly one grid point. Two squares with grid points on the same horizontal line are disjoint in x, in the order of their points, and two squares with grid points on the same vertical line are not. So the longest chain "left of" that ends with a square has as many members as the number of the vertical line through its grid point, and the same holds for the rows. So the nine upright squares form the 3 × 3 table of Theorem 21, and then the total is at most 3. ∎

The last step uses the linear problem in the proof of Theorem 21, which is a finite check with exact fractions. The rest is by hand.

**Corollary 36a.** In Theorem 36 let y be the length of the chord that the horizontal line through g cuts out of P. Then

  T − 9 ≤ K − y − (sum of the sides of type (1, 2)) + (sum of the sides of type (1, 0)).

So a square of type (1, 2) and one of type (1, 0) differ in side by less than K − K/(u + 1). The same holds for types (2, 1) and (0, 1) with the vertical line.

*Proof.* The three horizontal lines have total length 9, so Σm′d + y ≤ 9, where the sum runs over the upright squares with sides d. And Σm′d = Σd + (sides of type (1, 2)) − (sides of type (1, 0)), with Σd = T − K. The chord is longer than K/(u + 1) by (17). Squares of type (1, 2) have side at least 1 and those of type (1, 0) at most 1, so every pair contributes at least 0. ∎

**How this compares with k = 4.** The first steps hold for every k. In the packing of 17 squares in `small/seventeen.py` there are fourteen upright squares of type (1, 1), one of type (0, 1) and one of type (2, 1) (`code/grid_points.py`). So exactly one such pair separates that counterexample from the table. For k = 3 such pairs cannot help, by Theorem 37.

## Theorem 37 (one tilted square)

**Theorem 37.** If exactly one of ten squares in the unit square is tilted, then total ≤ 3, for every side, every tilt and every position.

This is best possible, since nine upright squares of side 1/3 have total 3. For 17 squares the same statement is false (`small/seventeen.py`).

*The reduction is by hand. The remaining cases are a finite check by a computer program (`grid/`), with floating point numbers, proved error bounds and exact fractions near tilt 0. It has not been checked in Lean, and nobody else has checked it.*

Units of 1/3. Let P be the tilted square with side K, tilt 0 < t ≤ 45° after a reflection, and τ = tan t ∈ (0, 1]. Suppose T > 9.

**Sizes.** By Theorem 21 we have K > 1/2. By the areas K < 9/5, since the nine others have total at most 3√(9 − K²), and this is at most 9 − K for K ≥ 9/5.

**Grid points.** Take offsets a, b with M(a) ≥ 10 and M′(b) ≥ 10 as in Theorem 36. Let Q have the numbers of lines μ and μ′, let c be the number of grid points in upright squares, and Z the sum of (m − 1)(m′ − 1) over the upright squares, Z ≥ 0. Then (19), with its equality 10 + G = M + M′ + Σ(m − 1)(m′ − 1), gives

  *(20) c ≥ 11 − μ − μ′ + Z.*

Also Σm ≥ 10 − μ and Σm′ ≥ 10 − μ′ over the upright squares. For K ≤ 1 we have μ = μ′ = 1. For K > 1 both are 1 or 2.

Every upright square has m, m′ ≤ 2. For μ = μ′ = 1 we have c = 9 and Z = 0, so m = 1 or m′ = 1, and as in Theorem 36 the other number is at most 2. If μ = 2 or μ′ = 2, then K > 1. An upright square of side d ≥ 2 would leave the area 9 − d² − K² for the other eight squares, so T ≤ d + K + √(8(9 − d² − K²)). This decreases in d ≥ 2 and in K ≥ 1, and at d = 2, K = 1 it is 3 + √32 < 9.

**The list.** So we know for every upright square which lines it meets, or between which lines it lies if it meets none in a direction. We use four more facts:

- squares that contain a common grid point do not exist, and a square with m = 0 has side at most 1, so it has m′ ≤ 1, and the other way round;
- squares that meet a common line are disjoint in the direction of this line. So by Theorem 35 no line meets five upright squares, and two lines that meet four each have a common one;
- a square that lies between two neighbouring lines and meets a third line does not meet a square that contains both crossings;
- if every upright square has m = m′ = 1, then c = 9 and they form the 3 × 3 table. Then T ≤ 9 by the linear problem of Theorem 21.

Up to rotations by 90° there remain, with the position of the lines of Q, 120,249 cases for (μ, μ′) = (1, 1), 2,683,164 for (2, 1), and 8,171,052 for (2, 2). The program `grid/cases.py` lists them.

**The conditions in one case.** The unknowns are the positions and sides of the upright squares, the corner of the box of P, K, K′ = K cos t, and a, b. The program only uses:

- T ≤ 9.75, since the areas give T ≤ √90 = 9.48…;
- all squares and the box of P lie in [0, 3]²;
- the position of every square and of Q relative to the grid lines;
- two upright squares are disjoint: one is to the left of, to the right of, below or above the other. If they meet a common line, the direction is known and the order too, up to the order of two equal squares;
- an upright square is disjoint from P: it is on the left, on the right, below or above the box of P, or beyond one of the four sides of P;
- on every grid line the sides of the upright squares that it meets add up to at most 3. If the line meets Q, the chord of P, which is longer than K/(u + 1), is added.

For fixed τ all of this is linear. With K′ the box has side K′(1 + τ), being beyond a side of P is a condition like r + τg ≤ τK′ for the depths r, g of the entering corner, and the coefficients are polynomials in τ of degree at most 2. The square root w = √(1 + τ²) in K = wK′ is replaced by polynomial bounds. The small depth of an entering square is written as τ times a new unknown.

**The check.** The program splits a case into the options for a pair of squares that is not separated yet, and the interval of τ if necessary. It closes a case when nonnegative multiples of the conditions add up to T ≤ 9. The multipliers are polynomials in τ, so this is a claim about signs of polynomials on an interval, and it is checked with Bernstein coefficients. The linear programs only propose multipliers. All sums have an error bound proportional to the sum of the absolute values of their terms. Near τ = 0 there are cases with T → 9, where the slack is only of the order τ². There the coefficients of the lowest orders are computed exactly with fractions, and only the higher ones with floating point numbers.

*Result.* All cases are closed for all τ in (0, 1], with K from 1/2 to 9/5 for (1, 1) and from 9/10 to 9/5 for the others (`grid/log.txt`). ∎

**Tests of the program** (`grid/README.md`): the conditions hold for the true coordinates of random packings; for random packings with total T₀ the false claim "total ≤ T₀ − 0.001" is never accepted; randomly changed cases that satisfy the conditions of the list are always in the list.

## Theorem 38 (consequences for several tilted squares)

Theorem 37 is about one tilted square, but it lowers the bounds for more. The proofs in this section are by hand and use Theorem 37.

**Corollary 38a.** Let ten squares with any tilts lie in the unit square. If all of them except one, P₀, satisfy the condition of Theorem 16 among themselves, and P₀ is disjoint from the box of each of them or lies beyond its chosen side, then total ≤ 3.

*Proof.* Straighten the others as in Theorem 16. Then only P₀ is tilted. ∎

**Lemma 38b (free corners).** Let P₁ and P₂ be disjoint tilted squares. Call a corner triangle of the box of one of them *free* if the other square does not meet it. Then two free triangles of different boxes are disjoint, except possibly for one pair of opposite corners (for example lower left at one box and upper right at the other). If there is such a pair, then all eight corner triangles are free.

*Proof.* Let z be a common interior point of free triangles D₁ and D₂. If the corners are not opposite, there is a direction parallel to an axis that points away from both corners or along their legs, for example "up" for two lower corners. Move z in this direction. The only side through which it can leave D₁ is the one shared with P₁, and the same holds for D₂ and P₂. The square that is reached first meets the triangle of the other one, which was free. If both are reached at once, they meet each other.

Let the corners be opposite. The convex hull H of P₂ and z lies in P₂ and D₂, because D₂ sits on a side of P₂. So H is disjoint from P₁, it meets D₁, and by Lemma 19 it meets no other corner triangle of the box of P₁. So P₂ meets none of the four. The same holds with the squares exchanged. If there were a second pair with a common point z′, take the hull of P₂, z and z′. The vertices of P₂ lie on the sides of its box, so they stay on the boundary of the hull, and the hull lies in P₂ and the two triangles at z and z′. It is disjoint from P₁ and meets two corner triangles of its box, against Lemma 19. ∎

So among N tilted squares we can keep at least 5 − N corner triangles at every box, so that no kept triangle meets another tilted square, and all kept triangles are pairwise disjoint. For every pair of tilted squares each of the two boxes loses at most one triangle: either the one that the other square meets, or one of the two in an opposite pair. (Test: `code/free_corners.py`.)

**Lemma 38c (shared squares).** Let θ = 1/N. Measure lengths in units of e, and let a, b be the legs of a corner triangle of the box of a square of size r, so a² + b² = r². An upright square of side d that covers the area w of this triangle has the gain w − θ(1 − d)². Suppose r is at most √2, 1.5855, 1.4205 for N = 2, 3, 4, and ab/(a + b) ≤ 1/2. Then the gains at one corner add up to at most the largest of

  ab/4, ab/4 + a(8θb + ab − 12θ)⁺/(4(4θb + 3a)), the same with a and b exchanged, and ab/2 − D,

where D = θa(2 − b)²/(4(θb + a)) + θb(2 − a)²/(4(θa + b)).

*Proof.* This is the proof of Lemma 15 with θ in place of 1. Now φ(σ) = (a(1 − σ) + 2θ)²/(4(θ + a/b)) − θ, and ψ in the same way. A square that lies completely inside the triangle meets no other kept triangle. So its full term (1 − d)² can be used here, and it has no positive gain for d ≤ 1/2. For several upper squares the inequality of the induction becomes, after division by a,

  8θ²b(2 − b) + a(12θ − 4θb − 2θb² − ab) ≥ 0.

The maximum of F has the same four cases. In case 2 the minimum of a quadratic polynomial gives the second expression. In case 4 one computes φ(0) = ab/4 − θa(2 − b)²/(4(θb + a)), and F = ab/2 − D. In case 3 both parts are positive with σ + τ = 1. This needs

  2/(b + √(b² + ab/θ)) + 2/(a + √(a² + ab/θ)) < 1,

and that never happens for these sizes. The two inequalities are checked on the whole range by `code/corner_sum.py`, with monotone bounds on small rectangles. ∎

For θ = 1 this is the old statement. The gain at a single side is never a problem: φ(0) ≤ ab/4 is the same as (b − 2)² ≥ 0, for every θ.

**Theorem 38.** Ten squares, exactly N of them tilted, with sides pⱼ and uⱼ = cos tⱼ + sin tⱼ, have total at most 3 + Σ′pⱼ(1 − 1/uⱼ), where one tilted square of your choice is left out of the sum. Moreover, the total is at most

| N | 2 | 3 | 4 |
|---|---|---|---|
| total | **3.0770** | **3.1089** | **3.1345** |

(Theorem 29 gave 3.1290 and 3.1468 for N = 2 and 3, and Corollary 39a gives 3.1440 for all N.)

*Proof.* Units of 1/3, total 9 + E, notation as in Theorem 29. Replace every tilted square except one by the upright square of side Kⱼ/uⱼ inside it. By Theorem 37 the new total is at most 9. This is the first claim. The mean over the N choices is

  (21) E ≤ ν ΣKⱼ(1 − 1/uⱼ), ν = (N − 1)/N.

**All corners together.** In Theorems 20 and 29 only the mean of the waste over the boxes was used. Keep triangles as after Lemma 38b. Each upright square enters at most one triangle of every box, so at most N kept triangles. Split its term (e − d)² equally among them. Then (14) gives

  (22) 2eE ≤ 9 − 18e + 10e² − Σⱼ[(Kⱼ − e)² + (5 − N)e²Vⱼ],

where Vⱼ is ab/2 minus the largest possible sum of gains at a corner of the box of Pⱼ, in units of e. If Vⱼ = ab/4 = Kⱼ²mⱼ/(4e²), the last term is ωKⱼ²mⱼ with ω = (5 − N)/4.

Let first Vⱼ ≥ ab/4 for all j. Add μ times (21) and take the maximum over each Kⱼ. With α = ω/2, E ≤ C follows from (2e + μν − μν/u)² ≤ 4γ(1 + α(u² − 1)) for 1 ≤ u ≤ √2, with γ = ((2e + μ)C − 9 + 18e − (10 − N)e²)/N. After multiplication by u² this is Q(u) ≥ 0 with Q(u) = (u − u₀)²(Au² + 2Au₀u + B) + R₁u + R₀:

| N | C | e | μ | u₀ | A | B | R₁ | R₀ | factor at 1 | rest at 1 and √2 |
|---|---|---|---|---|---|---|---|---|---|---|
| 2 | 0.2310 | 0.94 | 3.25 | 1.345 | 1.52717 | −1.45166 | 0.05465 | −0.01454 | 4.18 | 0.0401, 0.0627 |
| 3 | 0.3265 | 0.94 | 1.25 | 1.2255 | 0.91891 | −0.46521 | −0.00058 | 0.00424 | 2.71 | 0.0037, 0.0034 |
| 4 | 0.4035 | 0.945 | 0.5 | 1.175 | 0.45203 | −0.09380 | 0.01174 | −0.01113 | 1.42 | 0.0006, 0.0055 |

The quadratic factor increases in u ≥ 1 and is positive at 1, and the linear rest is positive at both ends. Written for one square, this says

  (23) μνKⱼ(1 − 1/uⱼ) − (Kⱼ − e)² − (5 − N)e²Vⱼ ≤ g, g = ((2e + μ)C − 9 + 18e − 10e²)/N,

and (23) for all j, whatever the reason, gives E ≤ C.

**The other values of V.** By `code/corner_sum.py`, (23) also holds with the other expressions of Lemma 38c, for all sizes in the lemma, with a margin of at least 0.037. If E > C, then |Kⱼ − e| ≤ √(9 − 18e + 10e² − 2eC), which is 0.5497 for N = 3 and 0.3970 for N = 4. So these are all sizes that can occur for N = 3 and 4.

*A square inside the triangle with d > 1/2 (N = 3, 4).* This needs δ = ab/(a + b) > 1/2, so r > √2, and δ ≤ r√2/4 ≤ 0.5606. Let such a square I have its lower left vertex at (x, y), the corner at the origin. Then x/a + y/b ≤ η = 1 − d/δ. There is only one such square, since each contains (1/2, 1/2). The squares left of I or below I cover at most xb + ya ≤ ηab. The squares above I lie above height 1/2, and as in Lemma 38c their gains add up to at most φ⁺ for the triangle above this height, which is below 0.05 for N = 3 and negative for N = 4 (checked by the same program), and the same holds for the squares to the right. So all gains add up to at most ηab + 2d − 1 + 0.1. This is linear in d, and at both ends of [1/2, δ] it is at most 0.24. On the other hand ab = δru > 0.85, so V > 0.18. The left side of (23) without V decreases for r ≥ √2, where it is at most g + 0.138 for N = 3 and below g for N = 4, and 2e²·0.18 > 0.31. So (23) holds.

**Large sizes for N = 2.** Here C = 0.2310 and √2·e = 1.3293…. Suppose E > C and K₁ > √2·e. By the first claim, used with either square, Kⱼ(1 − 1/uⱼ) > C, so uⱼ > Kⱼ/(Kⱼ − C) for both.

*If K₂ ≤ √2·e,* put h = (K₂ − e)² + 3e²V₂. For K₂ ≤ 1.18 we have V₂ ≥ ab/4 (same program), so with z = K₂ − C

  h ≥ (z + C − 0.94)² + (3C/8)(2z + 5C + 4C²/z + C³/z²) > 0.247,

a convex function of z with its minimum near z = 0.648. For K₂ > 1.18 we have h > 0.0576 + 3·0.09 > 0.247.
- If K₁ ≥ 1.426, then (22) without the waste at P₁ gives 2eE ≤ 0.916 − 0.2361 − 0.247, so E < 0.2303.
- If K₁ < 1.426, then u₁ > 1.193 and m₁ > 0.2116. Replace P₁ by a square of size √2·e with the same tilt inside it. The excess becomes E′ ≥ E − 0.0968. For the new square e²V₁ ≥ 0.0934, since e²ab/4 = e²m₁/2 and D ≥ 1/6 at r = √2. So 2eE′ ≤ 0.916 − 0.1515 − 0.2802 − 0.247 and E′ < 0.1264. So E < 0.2232.

*If K₂ > √2·e too,* then (14) and Theorem 26 give Σ(Kⱼ − e)² + ΣKⱼ²mⱼ/10 ≤ 0.916 − 2eC < 0.4818. So Kⱼ < 1.515, uⱼ > 1.179, mⱼ > 0.195, Kⱼ²mⱼ > 0.344, and Σ(Kⱼ − e)² < 0.413. So K₁ + K₂ < 1.88 + √0.826 < 2.789. Replace both by squares of size √2·e. The excess drops by less than 0.131. For the new squares e²Vⱼ ≥ 0.086, so 2eE′ ≤ 0.916 − 0.303 − 6·0.086, E′ < 0.052 and E < 0.19.

In all cases E < C, a contradiction. ∎

## Theorem 39 (order graphs and labels, any tilts)

By hand, for ten squares with any tilts. This carries the method of the proof for five squares (repository `erdos106-f5-one-tilted-square`) over to k = 3. It gives a classification, not a bound.

Units of 1/3. The projection of square i to an axis has length sᵢuᵢ.

For a square of side s put β = (s/2)(u + 1/u) ≥ s. For an upright square β = s, and at 45° it is 1.06s.

**Pairs.** For two disjoint squares A and B there is an axis on which the projections of A and B together span at least β_A + β_B ≥ a + b, measured from the start of the one with the smaller centre to the end of the other.

*Proof.* Take a separating line with normal (cos ψ, sin ψ), after reflections with 0 ≤ ψ ≤ 90° and B on the upper side. Let X and Y be the lengths from the start of A to the end of B on the two axes, and α = cos ψ/(cos ψ + sin ψ). Write u(ψ) = |cos ψ| + |sin ψ|. The centres differ along the normal by at least (a·u(ψ − t_A) + b·u(ψ − t_B))/2, and u(ψ) ≤ u(t)·u(ψ − t). So

  αX + (1 − α)Y ≥ (a/2)(u_A + 1/u_A) + (b/2)(u_B + 1/u_B) = β_A + β_B.

So X or Y is at least β_A + β_B. If the centre of B is before the centre of A on that axis, exchange them there. This makes the length larger. ∎

Choose one such axis for every pair, and draw an arrow from the square with the smaller centre to the other one. This gives two graphs G_x and G_y without cycles, and every pair is joined in exactly one of them.

**Paths.** If S₁ → S₂ → … → S_j is a path in one graph, then

  β₁ + β_j + Σ_{1<i<j} sᵢ/uᵢ ≤ 3.

*Proof.* Let eᵢ be the end of the projection of Sᵢ. Then e₂ ≥ β₁ + β₂ and eᵢ₊₁ ≥ eᵢ − sᵢuᵢ + βᵢ + βᵢ₊₁. Add these and use 2βᵢ − sᵢuᵢ = sᵢ/uᵢ. ∎

So a square in the middle of a path counts at least as much as the upright square of side s/u inside it, and a square at an end counts with its full side or more. The inequality for pairs is sharp.

**Labels.** Let h_x(i) be the number of squares in the longest path of G_x that ends with i, and h_y(i) the same for G_y.

**Theorem 39.** Two squares never have the same label (h_x, h_y). So in ten squares there is always a path of four, in G_x or in G_y. If there is no path of five, the ten squares have ten different labels in a 4 × 4 table. The squares with the same h_x form a path in G_y, and the squares with the same h_y form a path in G_x.

*Proof.* If i → j in G_x, then h_x(j) > h_x(i), and the same for y. Every pair is joined in one of the graphs, so the labels differ. Without paths of four there would be only nine labels. Squares with the same h_x are pairwise joined in G_y, and a graph without cycles in which every pair is joined has a path through all its squares. ∎

If all squares are upright, the paths are chains as in Theorem 35. For tilted squares the middle squares of a path count only with 1/uᵢ. So Theorem 35 does not carry over directly: this loss is of first order in the tilt.

**Corollary 39a (all packings of ten squares).** Ten squares in the unit square, with any tilts, have total at most **3.1440**.

*Proof.* Units of 1/3. By Theorem 39 there is a path of four squares S₁, …, S₄ (take the first four of a longer path), and s₁ + s₄ + s₂/u₂ + s₃/u₃ ≤ 3. Let θ = 0.117 and c = 0.991. Add θ times this inequality to the total:

  T ≤ 3θ + Σλᵢsᵢ, with λ = 1 − θ for S₁ and S₄, λ = 1 − θ/u for S₂ and S₃, and λ = 1 for the six others.

Put w = 1 + m/10 with m = (u² − 1)/2. Then λs ≤ ws²/(2c) + cλ²/(2w), and Σwᵢsᵢ² ≤ 9 by (13). So

  T ≤ 3θ + 9/(2c) + (c/2)(6 + 2(1 − θ)² + 2G), G = max (1 − θ/u)²/(1 + (u² − 1)/20) over 1 ≤ u ≤ √2.

Here G ≤ 0.8015. After multiplication by u² this says Q(u) ≥ 0 for

  Q(u) = 0.8015·u²(1 + (u² − 1)/20) − (u − 0.117)² = (u − 1.388)²(0.040075u² + 0.111248u − 0.006956) + 0.000365u − 0.000287.

(The coefficients are rounded.) The quadratic factor increases and is 0.144 at u = 1, and the linear rest is above 0.00007. So T < 9.4319, and the total is below 3.1440. ∎

If the two middle squares are upright, the same proof with θ = 0.293 and c = 1.061 gives 3.1214. The other rows and columns of the table do not lower the bound: in tables such as 4 + 3 + 3 only the row of four matters (computed for all 3,864 tables, floating point).

## Theorem 40 (only the middle of a path costs)

By hand, for every k, any number of tilted squares and any tilts. For k = 2 it says total ≤ 2 + p(1 − 1/u) for some middle square.

**Theorem 40.** Let k² + 1 squares with sides pᵢ and uᵢ = |cos tᵢ| + |sin tᵢ| lie in the unit square. Then there are numbers 0 ≤ mᵢ ≤ 1 with Σmᵢ = (k − 1)² and

  total ≤ k + Σ mᵢpᵢ(1 − 1/uᵢ).

So the total is at most k plus the sum of the (k − 1)² largest values of p(1 − 1/u). Replacing every square by the upright one inside it, with Theorem 1, gives the same with all k² + 1 squares in the sum. For ten squares these are four squares.

*Proof.* Units of 1/k, sides sᵢ. Take the order graphs G_x and G_y of Theorem 39, whose construction works for every k. A path is a path in one of the two graphs.

*Step 1: weights on paths.* There are weights w ≥ 0 on paths with total weight k, so that every square is covered with weight at least 1. To see this, look at the linear problem: maximise Σzᵢ for numbers zᵢ ≥ 0 such that the sum along every path is at most k. Given such z, let xᵢ be the largest sum along a path of G_x that ends just before i, and yᵢ the same for G_y. The upright squares with corner (xᵢ, yᵢ) and side zᵢ lie in [0, k]², and any two are disjoint, since they are joined in one graph. So Σzᵢ ≤ k² by the theorem for upright squares (short proof in Theorem 36). By duality there are weights of total at most k that cover every square. If the total is smaller, increase one weight.

*Step 2: ends.* Let cᵢ ≥ 1 be the weight that covers i, and eᵢ the weight of the paths that have i as an end. We can choose the weights so that every path has at least two squares and all eᵢ ≤ 1. A path with one square can be extended, since every square is joined to others. So covers with paths of at least two squares exist, and Σeᵢ = 2k for them. Among these take the ones with the smallest Σw·(number of squares), and among them one with the smallest Σ(eᵢ − 1)⁺. Suppose eᵢ > 1. Then cᵢ > 1. If i is an end of a path with at least three squares, move a little weight to the path without i. This is shorter, a contradiction. So i is an end only of paths {i, j}. Take one. There is a square l different from i and j with e_l < 1: otherwise Σe > k² − 1 + 1 = k² ≥ 2k. Move a little weight from {i, j} to {j, l}, which is a path. The length stays the same and Σ(e − 1)⁺ gets smaller, a contradiction.

*Step 3: the bound.* Add the inequalities for paths in Theorem 39 with the weights. Since β ≥ s,

  Σeᵢsᵢ + Σ(cᵢ − eᵢ)sᵢ/uᵢ ≤ k².

So Σsᵢ ≤ k² + Σ[1 − eᵢ − (cᵢ − eᵢ)/uᵢ]sᵢ, and the bracket is at most (1 − eᵢ)(1 − 1/uᵢ), because cᵢ ≥ 1. Put mᵢ = 1 − eᵢ. Then Σmᵢ = k² + 1 − 2k = (k − 1)². ∎

**Corollary 40a.** Ten squares, any number of them tilted, have total at most 3 + 2·max(1 − 1/uᵢ).

*Proof.* Four squares have sides with sum at most 2, because their areas add up to at most 1. ∎

For tilts up to 4° this is better than all other bounds that hold for any number of tilted squares. At 1° it gives 3.0341.

**Corollary 40b.** If no tilted square is a middle square of a path, in G_x or in G_y, then total ≤ k.

*Proof.* A tilted square is then only an end. So cᵢ = eᵢ for it, and in Step 3 its bracket is 1 − cᵢ ≤ 0. For upright squares uᵢ = 1. ∎

*Remark.* For k ≥ 4 the theorem holds too, so it cannot prove the conjecture alone: the counterexample with 17 squares has a tilted square in the middle. Tests: `code/cover.py` and `code/middle.py`.

## Theorem 41 (covers by lines)

By hand, for every k, any number of squares and any tilts.

Say that a line *crosses* a square if it passes through the interiors of two opposite sides. An upright square is crossed by every axis-parallel line that meets its interior. A square with tilt t < 45° and side p is crossed by the vertical lines of an interval of length p(cos t − sin t) in the middle of its box, and by the horizontal lines of such an interval.

**Theorem 41.** Suppose there are finitely many axis-parallel lines with weights of total k, such that every square is crossed by lines of total weight at least 1. Then total ≤ k.

*Proof.* A line cuts a chord out of every square that it crosses, and this chord is at least as long as the side, since it joins two opposite sides. The chords on one line are disjoint and have total length at most 1. So the sides of the squares that a line crosses add up to at most 1. Add this over the lines with their weights. ∎

There is no loss of first order in the tilt here, unlike in Theorems 39 and 40. For the k × k table with weight 1 on one line for each row the theorem is the usual argument by rows.

**Corollary 41a.** Let X be an upright packing in the unit square with positive sides, and suppose that lines of total weight k, none of them along a side of a square, meet every square with weight at least 1. Then there is ε > 0 such that every packing with the same number of squares, whose centres and sides differ by less than ε from those of X and whose tilts are all less than ε, has total ≤ k, however many of its squares are tilted.

*Proof.* The lines meet the upright squares at positive distance from their corners. So for small ε the same lines cross the changed squares. ∎

So a counterexample with ten squares cannot be close to such a packing X. In a counterexample every system of lines that crosses all squares with weight 1 has total weight above 3.

## Theorem 42 (all upright packings with total k)

By hand, for every k. Units of 1/k, notation of Theorem 36. Sides may be 0.

**Theorem 42.** Let k² + 1 upright squares in [0, k]² have total sides k², the maximum. Then exactly one of the following holds, up to exchanging the axes.

- (0) One square has side 0, and the others are the k × k grid of unit squares.
- (A) All sides are positive. There are k horizontal lines at distance 1 from each other that meet every square exactly once, and the sides of the squares on each line add up to k.
- (B) All sides are positive, and M(a) = M′(b) = k² for almost all offsets a and b. Then almost every choice of grid lines leaves at most one grid point uncovered, and k² − 1 ≤ Σd² ≤ k².

*Proof.* Let G be the number of covered grid points and Z = Σ(m − 1)(m′ − 1) ≥ 0. By (19) with its equality, M(a) + M′(b) = k² + 1 + G − Z ≤ 2k² + 1. So one of M, M′ is at most k² almost everywhere, say M. Its mean is k², so M = k² almost everywhere.

*M′(b) ≥ k² + 1 for a set of b of positive measure.* Then M′(b) = k² + 1 there. Take such a b that is not on an end of a square. The squares on the k lines give Σm′d ≤ k² = Σd, so Σ(m′ − 1)d ≤ 0. Also Σ(m′ − 1) = 0. So Σ(m′ − 1)(d − 1) ≤ 0. But no term is negative, since m′ is d rounded up or down. So all terms are 0. A square with d = 1 has m′ = 1 as well. So m′ = 1 for all squares. This is (A): sides 0 would have m′ = 0, and equality in Σm′d ≤ k² means that every line is full.

*M′ = k² almost everywhere.* Then G = k² − 1 + Z ≤ k², so Z ≤ 1, and G is k² − 1 or k². The mean of G is Σd². A square of side 0 has m = m′ = 0 and adds 1 to Z. So there is at most one, and if there is one, G = k² almost everywhere and Σd² = k². The other k² squares then have Σd = Σd² = k², so Σ(d − 1)² = 0. They are unit squares that fill [0, k]², which is the grid. Otherwise we have (B). ∎

Examples for (B) with k = 2: four squares of side 2/3 and one of side 4/3, in units of 1/2. In 21,000 random packings with total k for k = 2 and 3 only these three types occurred (`extremal/classify.py`). All packings of type (A) had a cover by lines of weight k, as they must, and none of the 409 packings of type (B) had one.

**Corollary 42a (small tilts).** Suppose that for some k there are packings of k² + 1 squares with total above k in which all tilts are arbitrarily small. Then a subsequence converges to an upright packing of type (0) or (B). So, for k = 3, there is t₀ > 0 with the following property: a counterexample with ten squares and all tilts below t₀ is close to the 3 × 3 grid with a tiny tenth square, or close to a packing of type (B).

*Proof.* Positions and sides lie in a bounded set. The limit is an upright packing with total at least k, so exactly k. For type (A) the k lines, with b not on an end of a square, are a cover as in Corollary 41a, so there is no counterexample nearby. ∎

This holds for any number of tilted squares.

**Remark (the tiny square must not be too small).** In a counterexample let e be the smallest side and dⱼ, mⱼ the other nine sides and their values m = |sin t cos t| (units of 1/3). Theorem 26 for the nine squares gives Σdⱼ²(1 + mⱼ/9) ≤ 9, and Σdⱼ ≤ (9 + Σdⱼ²)/2. So

  e > Σ dⱼ²mⱼ/18.

This holds for all tilts and sizes, not only near the grid. The first-order computation in `extremal/nearzero.py` suggests that near the grid e must be at least about the largest tilt.

## Theorem 43 (grid with a tiny square at a wall or a corner)

By hand, for every k. All squares may tilt. This treats a part of type (0) in Theorem 42.

Units of 1/k. Put φ(τ) = (u + 1/u)/2 − 1 = (u − 1)²/(2u) with u = cos τ + sin τ, for 0 < τ ≤ 45°.

**Lemma 43a.** Let P be a square of side e and tilt τ in the half-plane y ≥ 0. Let A = {x < x_A, y > y_A} and B = {x > x_B, y > y_B} be disjoint from P, with y_A, y_B ≥ 0. Put X = x_B − x_A and Y = y_A + y_B. Then max(X, Y) ≥ e(1 + φ(τ)).

*Proof.* Let e = 1. The box of P has side u. A convex set like A is separated from P by a side of the box or of P. So A is left of the box, above the box, or beyond the upper left side of P, and B similarly on the right. If one of them is above the box, then Y ≥ u. If both are beside the box, then X ≥ u. And u ≥ (u + 1/u)/2 = 1 + φ.

*A beside the box, B beyond the side.* Let r and g be the depths of the corner of B in the box from the right and from the top, and p, q the legs of the upper right corner triangle, {p, q} = {cos τ, sin τ}. Then r/p + g/q ≤ 1, X ≥ u − r and Y ≥ u − g. So X/p + Y/q ≥ u(1/p + 1/q) − 1 = (u² − pq)/(pq). Divide by 1/p + 1/q = u/(pq). A weighted mean of X and Y is at least (u² − pq)/u = u − (u² − 1)/(2u) = 1 + φ.

*Both beyond the sides.* The legs of the upper left triangle are q and p. With depths r′, g′ of A we have r′/q + g′/p ≤ 1, X ≥ u − r − r′ and Y ≥ 2u − g − g′. If q ≥ p, take the weights p/u for X and q/u for Y. Then (p r + q g)/u and (p r′ + q g′)/u are at most max(p², q²)/u = q²/u and pq/u. So the mean is at least p + 2q − (q² + pq)/u = p + 2q − q = u. If p ≥ q, exchange the weights and the roles of A and B. ∎

**Theorem 43.** For every k and every τ₀ > 0 there is h > 0 with the following property. Let k² squares have sides and centres within h of those of the k × k grid of unit squares, and tilts at most h. Let a further square have side e ≤ h, tilt between τ₀ and 45° (up to symmetry), and centre within h of a wall of [0, k]². Then total ≤ k in the original units.

*Proof.* C stands for constants that depend only on k. Let t be the largest tilt of the k² squares and T₀ the sum of their sides. A line *crosses* a square if it meets two opposite sides or passes through its centre. The chord is then at least the side, so Theorem 41 holds for these lines. Let the wall be y = 0, and let (x, y) be the centre of the small square P.

*If a vertical line through the centre of P crosses all squares of a column,* use it and one line for each other column. Then T ≤ k² by Theorem 41. So we may assume that x is within Ch of the side of a column.

*The tilts are not much larger than e.* Theorem 26 for the k² squares gives T₀ ≤ k² − Σd²m/(2k²), as in the remark after Theorem 42. So T ≤ k² if t ≥ Ce. Let t < Ce.

*Heights.* Let H be the largest height of a lower vertex or of the next vertex on the lower side among the squares of the bottom row, so that horizontal lines just above H cross the whole row. If the centre of P is above H, the line through it crosses P and the row, and T ≤ k². So let y ≤ H. Let S be the square where H is attained. There is a vertical line that crosses all squares of the column of S at distance at most Ch from the vertex at height H. The lower side of S has slope at most Ct, so on this line S starts at height at least H − Cth. So T₀ ≤ k² − H + Cth. If H ≥ e + Cth, then T ≤ k². So let H ≤ e + Cth ≤ 2e.

*The two neighbours.* Let A and B be the squares of the bottom row to the left and to the right of the place of P. If P is near a corner of [0, k]², one of them is replaced by the wall x = 0 or x = k. Let x_A be the right end of A and x_B the left end of B on the horizontal line just above H. Let y_A and y_B be the heights at which A and B start on vertical lines that cross their columns and are within Ch of the place of P. Then

  T₀ ≤ k² − (x_B − x_A) and T₀ ≤ k² − (y_A + y_B).

(With a wall in place of A take x_A = 0 and y_A = 0.) All this happens at heights below Ce and within Ch in x. So the sides of A and B deviate from the two quadrants with corners (x_A, y_A) and (x_B, y_B) by at most Cth ≤ Ceh there. So P is disjoint from quadrants whose corners are moved by at most Ceh, and Lemma 43a gives max(x_B − x_A, y_A + y_B) ≥ e(1 + φ(τ)) − Ceh. So

  T = T₀ + e ≤ k² − e(φ(τ₀) − Ch),

which is at most k² for small h. ∎

At an inner crossing the theorem is false for k = 4. There the diagonal neighbours at the other crossings matter: without the condition that they are disjoint the linear problem gives no bound at all, for k = 3 as well (`extremal/diagonals.py`). At walls and corners these conditions are not needed, which is why the proof is short.

## Theorem 44 (grid with a tiny tilted square, k = 3)

This settles type (0) of Theorem 42 for ten squares, as long as the tilt of the tiny square stays away from 0. All squares may tilt. For k = 4 the same statement is false. The reduction is by hand, and the linear problem is a finite check with exact fractions (`small/tilted/`).

**Theorem 44.** For every τ₀ > 0 there is h > 0 with the following property. Let nine squares have sides and centres within h (units of 1/3) of those of the 3 × 3 grid of unit squares, and tilts at most h. Let the tenth square have side e ≤ h and tilt between τ₀ and 45° (up to symmetry), at any place. Then total ≤ 3.

**The linear problem with tilts.** Take the linear problem of Theorem 21 at a crossing (r, c). Give each of the nine squares one more unknown v, half of its tilt. To first order the upper end of its left and of its right side moves by −v in x and the lower end by +v, and the right end of its lower and of its upper side moves by +v in y and the left end by −v. The conditions are:

- neighbours in a row or column, and the walls: the old condition at both ends of the common side;
- diagonal neighbours at each of the four inner crossings: the old "or", for the two corners at the crossing;
- the tiny square and the squares at its crossing: the old "or" of three conditions, for the corner at the crossing.

*Claim.* For every tilt 0 < τ ≤ 45° of the tiny square and all real values of the unknowns, 1 + Σu < 0.

As in Theorem 21, `small/tilted/certificates` has multipliers N(q)/D(q), q = tan(τ/2), for the crossings (0, 0), (0, 1), (0, 2) and every combination of choices, on intervals that cover 0 < q ≤ 29/70, and for (1, 1) on intervals that cover 0 < q ≤ 41/99. The crossing (1, 1) needs between 626 and 820 cases on each of 14 intervals. They combine the conditions to 1 + Σu ≤ −V(q) with V > 0. `small/tilted/check_free.py` checks this with exact fractions and the standard library of Python only.

*The last bit at (1, 1).* 45° is q = √2 − 1 = 0.41421…, just above 41/99 = 0.41414…. Let τ₁ be the tilt with q = 41/99 and d = 45° − τ₁, so tan d = 1/8119. A square of side 1 and tilt between τ₁ and 45° contains a square of tilt τ₁ with the same centre and side at least 1/(cos d + sin d) ≥ 1/(1 + tan d). At τ₁ all certificates have V > 0.01. So 1 + Σu ≤ 1 − 1.01/(1 + tan d) < 0.

With all v = 0 this is the problem of Theorem 21. So tilts of the nine large squares do not help to first order.

*Proof of the theorem from the claim.* C stands for absolute constants. Let t be the largest tilt of the nine squares. As in the proof of Theorem 43, T ≤ 9 if t ≥ Ce, so let t < Ce.

The tenth square P is disjoint from squares that nearly fill [0, 3]², so its centre is within Ch of a line of the grid. Suppose that the centre is not within Ch of a crossing of these lines or of a point where they meet the walls. Then the vertical or the horizontal line through the centre of P crosses all three squares of a column or a row, in the sense of Theorem 43. With one line for each of the other two columns or rows Theorem 41 gives T ≤ 9.

So let P be within Ch of the crossing (r, c). Write the sides of the nine squares as 1 + e·u, their positions as the grid plus e times the unknowns, and the tilts as 2e·v. The unknowns may be large, since h/e is not bounded. This does no harm, because the claim holds for all real values. All sides of the nine squares have slope at most Ct against the axes. Every condition compares points of two squares whose distance from the ideal points in the grid is at most Ch. So the exact conditions of being disjoint differ from the linear ones by at most Cth ≤ Ceh, and by terms of order t² ≤ Ceh. Here one uses that squares next to each other in a row are separated by a line that is nearly vertical, squares next to each other in a column by one that is nearly horizontal, and diagonal neighbours by one of the two, in all three cases a side of one of the squares. For P against the quadrant at the corner of a neighbour the three choices are those in the proof of Lemma 43a.

So the unknowns satisfy the linear conditions for one combination of choices with errors at most Ch. The multipliers are bounded for τ in [τ₀, 45°], and the minimum m₀ of V there is positive. So

  T = 9 + e(1 + Σu) ≤ 9 − e(m₀ − Ch),

which is at most 9 for small h. ∎

**What is left for small tilts.** Together with Corollary 42a and Theorem 41 this leaves, near the grid, only packings in which the tilt of the tiny square goes to 0 as well. There V is of the order τ³ at the inner crossings, and the errors of second order count.

## Theorem 45 (aligned sides, for type (B))

By hand, for every k and any number of tilted squares. This is a tool for packings close to type (B) of Theorem 42, where straight lines alone do not give a cover.

**Setting.** Units of 1/k. X is an upright packing in [0, k]² with positive sides. A packing Y is *h-close* to X if it has the same number of squares, sides and centres differ by at most h, and all tilts are at most h. Counterclockwise tilts are positive. Let V and U be squares of X such that the right side of V and the left side of U lie on the same line x = x₀, and such that no horizontal line meets the interiors of both. Let In be the set of the squares of X that have x₀ in the interior of their projection.

For a square S and one of its ends (upper or lower) let left(S, end) be the set of the squares of X to the left of S that meet a horizontal line just inside this end of S, and right(S, end) the same on the right.

**Theorem 45.** For every X there is h > 0 such that for every packing Y that is h-close to X the sides s of Y satisfy at least one of the following.

- (Y) s(V) + s(U) + Σ_{In} s ≤ k;
- (X) Σ_{left(V, v)} s + s(V) + s(U) + Σ_{right(U, u)} s ≤ k, where v is the upper end if V has tilt ≥ 0 and the lower end otherwise, and u is the lower end if U has tilt ≥ 0 and the upper end otherwise.

If V and U touch in X, that is in a corner, this holds as long as V and U are separated in Y by a line that is nearly horizontal.

*Proof.* C stands for constants that depend on X. Let the vertical lines that cross a square S of Y, through its upper and its lower side, be those with x in [α(S), β(S)].

*A common line.* If β(V) ≥ α(U), some vertical line crosses V, U and all squares of In. The chords are at least as long as the sides, so (Y) holds.

Now let w = α(U) − β(V) > 0. Let t and t′ be the absolute tilts of V and U, and s, s′ their sides.

*The horizontal sum.* Let V have tilt t ≥ 0. Then β(V) is the x-coordinate of the upper right vertex, and this is s·cos t more than that of the upper left vertex. The horizontal line at distance Ch below the upper left vertex crosses V and all squares of left(V, upper end). It meets the left side of V at most Cth to the right of the upper left vertex. So β(V) ≥ Σ_{left} s + s·cos t − Cth. For t < 0 use the lower end. In the same way α(U) ≤ k − Σ_{right} s − s′·cos t′ + Ct′h. Together

  Σ_{left} s + s + s′ + Σ_{right} s ≤ k − w + C(t + t′)h + (s t² + s′t′²)/2.

As t, t′ ≤ h, (X) holds if w ≥ C₁(t + t′)h.

*A small gap.* Let 0 < w < C₁(t + t′)h. Order V, U and the squares of In by height. Consecutive ones are separated by nearly horizontal lines, and such a line can be chosen along a side of one of the two. For two squares that touch only in a corner this is the additional assumption. Go up along the line x = α(U) or x = β(V), starting on the one that crosses the lowest square of V and U, and change to the other line between two consecutive squares between them. Both lines cross all squares of In. At the change the separating line rises or falls by at most 2τw, where τ is the largest absolute tilt of the squares of the path. So the chords of the path add up to at most k + 2τw ≤ k + 4C₁τ²h, because t, t′ ≤ τ. But a chord through two opposite sides of a square with side s₀ and tilt τ is s₀/cos τ ≥ s₀ + s₀τ²/2. So the sum of the sides is at most k + 4C₁τ²h − s₀τ²/2, where s₀ is at least half of the smallest side of X. For small h this is at most k, which is (Y). ∎

The same holds with the axes exchanged. Several pairs with the same x₀ can be used at once: if (Y) comes from a common line or a small gap for all pairs from a set of squares V and a set of squares U, then all of them together with In have sides with sum at most k.

**Both sums together.** The proof gives more. If w is above the small window, then the sum in (X) is at most k − w/2, and the sum in (Y) is at most k + Cτw. So for every fixed θ > 0 and small h there is a number w′ = w/2 ≥ 0 with

  (sum in (X)) ≤ k − w′ and (sum in (Y)) ≤ k + θw′,

and in the other case (Y) holds exactly.

**Paths with a favourable sign.** Let S₁, …, S_m be squares of X that follow each other from left to right, such that consecutive ones have a common horizontal line through their interiors. Take a path from left to right that passes from Sᵢ to Sᵢ₊₁ at the height yᵢ. The width that it uses in a square of Y with tilt t, side s and heights y (left) and y′ (right) is s/cos t − (y′ − y)·tan t. So if the path goes up only in squares with t ≤ 0 and down only in squares with t ≥ 0, then Σ s(Sᵢ) ≤ k. On the other axis: to the right only for t ≥ 0, to the left only for t ≤ 0.

**A finite test.** Let X have total k². Take changes dᵢ of the sides, a sign for each tilt, one of the two cases for each aligned pair, and w′ ≥ 0. Ask for the largest Σdᵢ under the conditions above, but only those for which the sum in X is *equal* to k. For such a sum "at most k" means that its change is at most 0. A sum below k in X gives no condition for small changes. If the answer is 0 for some θ > 0, no counterexample is h-close to X for some h > 0: a packing with Σs > k² would give such changes with a positive sum.

*Example.* For k = 2 take the squares with side 4/3 at (0, 0), and with side 2/3 at (4/3, 0), (4/3, 2/3), (0, 4/3), (2/3, 4/3). The last two on the right and on the top touch in the corner (4/3, 4/3). Call them U and V. If they are separated by a nearly horizontal line, either the right column with V on top has sum at most 2, or the top row with U has sum at most 2. In both cases the remaining two squares, the big one and one small one, also have sum at most 2 on a line. So the total is at most 4.

## Theorem 46 (all packings of type (B) for k = 3)

This is a computer result in floating point.

**Theorem 46.** For k = 2 there are 7 families, and for k = 3 there are 594 families of upright packings with total k², up to numbering and the symmetries of the square, with the following property. Every packing of type (B) has a cover by k lines, or it lies in one of the families. Each family is given by linear inequalities.

*Method.* By Theorem 42, M(a) = k² for almost all a. M is constant to the right of 0, so M = M′ = k² for the grid lines 0+, 1+, …, (k − 1)+. A square on the line 0+ touches the wall, which leaves few cases. Then G − Z = k² − 1, so either all grid points are covered and Z = 1, or one is not covered and Z = 0. The program goes through all assignments of lines to squares and through all ways to separate the pairs on an axis. For k = 3 there are 185,219 assignments and 174,711 order graphs with total 9, and 2,777 up to symmetry after the grid is removed. If a family has a cover by k lines, the other packings in it have a pair whose needed overlap fails. This is again a family, with one more inequality. This ends with 4,341 families, and 594 of them have no cover.

*Check.* Of 395 random packings of type (B) for k = 3 and 188 for k = 2, made without this list, all lie on a listed order graph.

**Result of the test of Theorem 45 for whole families** (`typeB/stage2.py`).

| | families | closed | open |
|---|---|---|---|
| k = 2 | 7 | 7, with all parts | 0 |
| k = 3 | 594 | 438 | 156 |

"Closed" means closed at a generic point and everywhere else where the used strict inequalities hold. The other parts are families of smaller dimension or with other neighbours. For k = 2 all of them are closed too. For k = 3 some of them are open.

With all parts, the run for k = 3 treated 6,100 families and ended. 329 of them were open, in two halves of the list that may contain the same family twice. Two of these are open only because of the time limit of the integer program. For the other 327 the test was repeated with θ = 0.001 instead of 0.01. The value became smaller by a factor of about 10 or more in every case. So these families fail only by the term θw′ and not at first order. What decides there is a comparison of (tilt)·(gap) with (tilt)².

*Example of an open family.* The rows C + E + G, a + b + g + H, D + F + I with sums 3, where in the middle row a lies in the lower part of b and g in the upper part, and the upper side of a and the lower side of g are on one line. If a gap w opens between these two sides and b has the unfavourable tilt τ, the middle row has room for τw more. On the other side the chords of b and g gain about half of the squares of their tilts.

## Theorem 47 (second-order comparison)

By hand, for every k and any number of tilted squares. This is for upright packings X of type (B) that the test of Theorem 45 leaves open. Units of 1/k, X, Y and h as in Theorem 45.

**The jump inequality.** Take a cover of the squares of X by full lines and by paths as in Theorem 45, with weights that add up to 1 for every square. So the weights add up to k. Let such paths with total weight λ change once from squares with their right side on the line to squares with their left side on it. Let w be the largest gap in Y between a square V of the first kind and a square U of the second kind on the path, and let the change be inside the square b, which has the tilt t_b. If w ≤ 0, or if t_b has the favourable sign, then for small h

  Σs ≤ k² − ½ Σ sᵢtᵢ².

Otherwise

  Σs ≤ k² + λ·w·tan|t_b| − Σ sᵢ(1/cos tᵢ − 1).

This follows from the length s/cos t ∓ w·tan|t| of the path in b. If the two squares next to the change touch in a corner and no square is between them, the change happens along a side of one of them, and |t_b| is the larger one of their unfavourable tilts. All pairs V, U on the path have to be tested.

**The gap needs tilts.** Every pair of squares that touch in X along a segment gives two linear inequalities for the changes of centres, sides and tilts, up to an error C·h·max|t|, one for each end of the segment. The same holds for the walls, and for corner contacts with one of two axes. Let W(t) be the largest gap w that these inequalities and Σd ≥ 0 allow at first order. W is concave, piecewise linear and homogeneous.

**Theorem 47.** Suppose that for every choice of the axes at the corner contacts there is a cover with only one aligned pair and

  λ·W(t) − ½ Σ sᵢtᵢ² < 0 for all t with |t_b| = 1 and unfavourable sign. (*)

Then there is h > 0 such that no packing that is h-close to X has Σs > k².

*Proof.* Let Σs > k². By the jump inequality w > 0 and t_b ≠ 0 is unfavourable. By linear programming duality W(t) is a minimum of finitely many linear functions, and the multipliers also give w ≤ W(t) + C·h·max|t|. The left side of (*) is strictly concave in t, so its maximum on |t_b| = 1 is some −m < 0, and for large t it is below −c·max tᵢ². So λ·w·|t_b| − ½Σsᵢtᵢ² ≤ −c′·max tᵢ² + C·h·max tᵢ² with c′ > 0. The error from tan and cos is of fourth order. For small h the sum is at most k². ∎

(*) is a convex quadratic problem.

**The tie.** Some packings give exactly 0 in (*). In all of them V and U touch in a corner, the largest value belongs to t with only one tilted square, U, with side s, and W = s/2. The square beside U has its corner at the height of the centre of U. Let only U be tilted, by t > 0, and let e be the distance by which the centre of U is beyond this corner. In the coordinates of the crosswise sum the width of U between its lower left vertex and the height of the corner is s/(2cos t) + (s/2)cos t − (s/2)sin t + e·tan t. If Σs > k², this gives

  w < (s/2)·sin t − (s/2)(1 − cos t)²/cos t − e·tan t,

and with the jump inequality

  Σs − k² ≤ −s(1 − cos t)²/(2cos t) − e·tan² t.

So e ≥ 0 is enough. The first-order inequalities give e = s·t when w = W. So the loss is s·t³ at leading order. This is a proof for one tilted square and at leading order. The other tilts are not treated in full here.

**Result of the test** (`typeB/second.py`, `third.py`, `random_points.py`, floating point, k = 3).

| points X | number | (*) holds | tie, e = s·t | open |
|---|---|---|---|---|
| one general point in each of the 329 open families of Theorem 46 | 329 | 311 | 18 | 0 |
| random packings of type (B), vertices and inner points | 349 | 331 | 18 | 0 |

For k = 2 all 387 random points satisfy (*). This is a test of single packings. It does not prove (*) for all packings in the families, because the coefficients of W depend on the packing.

*Control with real packings* (`control.py`). For fixed small tilts t = ε·t* the largest total near X was computed from exact conditions for disjoint squares. With ε and the size of the neighbourhood going to 0, the loss divided by s·ε³ went to 1 in the ties (0.925, 0.962, 0.975 and 0.931, 0.965, 0.977). In 9 of the 10 other cases the total was below the bound. One exceeded it by 0.07ε² for a neighbourhood of 0.05, and the excess went away for smaller ones (−0.5045, −0.5024, −0.5012 for the bound −0.5).

## Theorem 48 (type (B) is excluded for k = 3)

The reductions are by hand. The finite checks are done by computer in floating point.

**Theorem 48.** Let k = 3. For every upright packing X of type (B) there is h > 0 such that no packing that is h-close to X has Σs > k². The number of tilted squares does not matter. For k = 2 the same holds, which also follows from f(5) ≤ 2.

**Corollary 48a.** For every δ > 0 there is t₀ > 0 such that every ten squares with total side above 3 in the unit square, with all tilts below t₀, are within δ of the 3 × 3 grid with a tenth square of side at most δ.

*Proof of the corollary.* Otherwise a sequence of counterexamples with tilts going to 0 converges to an upright packing with total k² that is not of type (0). By Theorem 42 it is of type (A) or (B). Both are impossible, by Corollary 42a and Theorem 48. ∎

**One certificate for a whole family.** Let F be a family of Theorem 46, a polytope. Fix nonnegative multipliers for the first-order inequalities. They give w ≤ Σ cᵢ(X)tᵢ. The heights at which the inequalities are used are linear functions of the packing, so all cᵢ are linear in X. The largest value of λ·w·|t_b| − ½Σsᵢtᵢ² for |t_b| = 1 is then

  G(X) = λ·c_b(X)·sign(t_b) − s_b(X)/2 + Σ_{i≠b} λ²cᵢ(X)²/(2sᵢ(X)).

The function c²/s is convex for s ≥ 0, and the rest is linear. So **G is convex on F**. It is negative on all of F, apart from faces on which it is 0, if it is at most 0 in all vertices. The multipliers do not depend on X. They are found by a cone program and then checked by direct evaluation at the vertices. If one set of multipliers is not enough, F is cut into simplices. The inequality for two squares in contact is used at any height inside the contact, also at the heights of the edges and centres of other squares. This is needed at the walls as well.

The certificate uses that certain pairs of squares overlap in one coordinate. The part of F where such an overlap fails is a polytope again and is treated as a new family.

**Result** (`typeB/families.py`). For k = 3 the 594 families lead to 9,852 cases, counted in two halves of the list: 4,503 of them have a square of side 0 and are the grid, 4,013 are repeated, and the other 1,336 are closed. No case is open. The certificates use 1,340 cells. For k = 2 all 37 cases are closed.

**The ties.** G = 0 is the best possible value on a small set. Its points were collected at the vertices, edges and triangles of all 1,336 closed cases (`ties_collect.py`). Up to symmetry they form two triangles. One vertex of both is the grid with a square of side 0. In units of 1/3 the other vertices are

| | sides |
|---|---|
| first triangle | 2/3 four times, 1 five times, 4/3 |
| | 3/5 twice, 4/5 three times, 1 three times, 6/5 twice |
| second triangle | 2/3 four times, 1 five times, 4/3 |
| | 1/2, 2/3 twice, 5/6 twice, 1 three times, 7/6, 4/3 |

The packings with four sides 2/3 consist of five unit squares in the shape of an L and of the extremal packing of f(5) = 2 in the rest. In the first triangle the hole of the small packing is at the wall, in the second one it is next to the L.

**Lemma 48b (ties with any tilts).** Let X be a tie, and let U be the square with |t_U| = τ = |t_b| in the scenario. Let the multipliers satisfy

- (a) cᵢ(X) = 0 for all i ≠ U (for V and U only up to the sign that their tilt has in the scenario);
- (b) for the first-order changes z of centres and sides, the inequalities at X, with only U tilted by τ, imply g(z) ≤ −κτ with κ > 0, where g is the change of the linear part of G. They also imply g(z) ≤ −ε|ℓᵢ(z)| + Cτ for the change ℓᵢ of every cᵢ, i ≠ U.

Then no packing h-close to X has Σs > k², for some h > 0.

*Proof.* Let Σs > k², with the distance to X at most h. The inequalities in (b) hold with errors at most Cτ² + C·Σ_{i≠U}|tᵢ|. An average of them gives g ≤ −κ′τ − ε′Σ|ℓᵢ| + C·Σ|tᵢ| + Cτ². The coefficients in the packing itself are cᵢ = ℓᵢ + O(τ). So

  Σs − k² ≤ τ²g + τ·Σ_{i≠U}(|ℓᵢ| + Cτ)|tᵢ| − ½ Σ_{i≠U} sᵢtᵢ² + Cτ⁴.

The largest value over the tᵢ of the terms with tᵢ is at most Cτ²Σℓᵢ² + Cτ⁴. As |ℓᵢ| ≤ Ch, the first part is smaller than ε′τ²Σ|ℓᵢ| for small h. What remains is at most −κ′τ³ + Cτ⁴ < 0. If the gap w is smaller than its largest value by η, the loss τη is larger than the change Cητ² in (b). ∎

(a) and (b) are linear conditions for the multipliers together with the multipliers of (b). They were solved for each of the 12 classes: the interiors, edges and vertices of the two triangles without the grid, for all choices of the axes at corner contacts (`ties.py`). At a corner contact where the squares are separated along one axis only, the inequality for the other axis is reversed and was used as well. All 12 classes are closed, with κ at least 0.875·s. In most cases κ = s, as in the calculation by hand in Theorem 47.

**What this rests on.** The list of Theorem 46 and the checks here are computations in floating point, not exact arithmetic. No one else has checked them. Independent checks: 583 random packings of type (B) lie on the list, 2,192 random packings of type (B) pass a first version of the test of Theorem 47 one by one, and 736 more pass the full test, and the predicted losses agree with the largest totals of real packings.

## Theorem 49 (small tilts, k = 3)

**Theorem 49.** For every packing of type (0) for k = 3, that is the 3 × 3 grid with a tenth square of side 0, there is h > 0 such that no packing of ten squares with positive sides that is h-close to it, with all tilts at most h, has total above 3.

**Corollary 49a (small tilts).** There is t₀ > 0 such that ten squares in the unit square with disjoint interiors have total side at most 3 if every square is tilted by at most t₀. The number of tilted squares does not matter.

*Proof of the corollary.* Otherwise there are counterexamples with largest tilts going to 0. By Corollary 42a and Theorem 48 a subsequence converges to a packing of type (0), against Theorem 49. ∎

The proof gives no value for t₀. For k = 4 the corollary is false, by the 17 squares of C. Silverstein.

*Proof of Theorem 49.* Units of 1/3. Let P be the tiny square, with side e and tilt τ ≥ 0, let tᵢ be the tilts of the others and t their largest absolute value. C stands for absolute constants. Suppose that the total is above 9. By Theorem 44 we may take τ as small as we like. As in the proof of Theorem 43 we have t ≤ Ce, and P is close to a crossing (r, c) of the grid lines.

*1. Everything happens at the scale e.* Centres and sides satisfy the inequalities of the upright order graph up to C(t + eτ) ≤ Ce, and Σs ≥ 9. By Hoffman's lemma there is an upright packing with total 9 at distance at most Ce. Its tenth square has side at most Ce. There are finitely many order graphs, the set of their packings with total 9 is a polytope for each, and a packing with a side 0 is the grid. So the other nine squares differ from the grid by at most Ce. Hence all changes of the nine squares are at most Ce, and the exact conditions of being disjoint differ from the first-order ones at the scale e by at most Cet.

*2. The place of P.* P is separated from each of the squares at the crossing along one axis. Suppose that P is separated from its neighbours in a column along the column, for example from the squares below and above it in the left column. Follow this column with P by a path. Let W be the distance by which the crossing lines of P are beyond the crossing lines of a square of the column. As in Theorem 47

  T − 9 ≤ τ·W₁⁺ + C·t·max W⁺ − ½eτ² − ¼ Σtᵢ²,

where W₁ belongs to the neighbour of P on the side where the path needs the unfavourable direction of the tilt of P. For the other tilts we use:

- (i) At τ = 0 the first-order inequalities and Σd + e ≥ 0 give W ≤ 0 for all three squares of the column, for *all real values* of the nine tilts (`small/flat/gap.py`, floating point). So W ≤ Ce(τ + t).
- (ii) For all small τ and errors at most eδ in the inequalities, W₁ ≤ e(τ/2 − 0.3τ² + 24δ), again for all real values of the nine tilts, for at least one such column or row. In the remaining cases T ≤ 9 − eτ/3 + Ceδ. This is proved with exact fractions (`small/flat/exact.py`).

In (ii) the multipliers are solved exactly at tan(τ/2) = 10⁻⁴⁰⁰. They are quotients of polynomials with small coefficients. By a bound for the roots a sign at this value holds for all smaller tilts. As Theorem 44 allows any τ₀, this is enough. At walls and corners much more is true.

*3. The tilt τ is large compared with e.* Take δ = Ct. Then

  T − 9 ≤ −0.3eτ³ + C·e·t·τ + C·e·t² − ¼t² + C·eτ·t ≤ −0.3eτ³ + C′e²τ².

This is negative if e < ητ for a constant η > 0. The same formula shows t ≤ C″eτ if T > 9, whatever e/τ is.

*4. The tilt τ is at most e/η.* Now t ≤ C″eτ, which is small compared with e. So at the scale e the packing converges to an upright packing X with total 9 near the grid. Such X, divided by e, form a compact set. If X is not a tie, the certificates of Theorem 48 have G(X) < 0. G is convex and at most 0 at the grid, so G/e stays below a negative constant near X at the scale e, and the proof of Theorem 47 applies with errors C(t + eτ)/e ≤ Cτ. If X is a tie, Lemma 48b applies at the scale e, provided that the tilts tᵢ do not appear at first order in (b). Otherwise there would be a term Cτ²tᵢ, which is not small compared with eτ³ when τ and e are of the same size. The heights of the corners at P contain the tilts of the neighbours, and this has to be taken into account. With this additional condition, (a) and (b) were checked for the six classes of ties whose closure contains the grid (`typeB/ties.py`, floating point). All six pass, with κ = 7/8 or 1. The remaining terms are −κ′eτ³ + C(e + τ)eτ³ < 0. ∎

**Remark.** The loss in the worst case is about e·τ³, for one tilted square in the hole of the small packing described after Theorem 48. For k = 4 the same program finds the counterexamples (`small/flat/control.py`). At the inner crossing (1, 1) the largest first-order change of the total, in units of e, and W₁/(eτ) there are −0.00010 and 0.46 for k = 3, and +0.00029 and 0.62 for k = 4, at τ = 0.05. At τ = 0.15 they are −0.00212 and 0.41, and +0.00092 and 0.54. So the line 1/2 separates k = 3 from k = 4.

**What this rests on.** Theorem 37 (one tilted square), Theorem 44 and part (ii) use exact fractions or interval bounds. Theorems 46 and 48, part (i) and the ties use floating point. Nothing here was checked in Lean or by other people.

## Theorem 50 (two tilted squares, k = 3)

The reduction is by hand. The cases are checked by a computer program in floating point (`pair/`).

**Theorem 50.** Let ten squares with disjoint interiors lie in the unit square, exactly two of them tilted. Let both tilted squares have side at most 1/3 and a tilt of at least 0.2 (11.46°) against the walls. Then the total is at most 3.

Units of 1/3. Let K₁, K₂ ≤ 1 be the sides of the tilted squares and t₁, t₂ their tilts in (−45°, 45°]. By exchanging and reflecting we may assume t₁ ≥ |t₂| ≥ 0.2. Suppose T > 9.

**Eight upright squares have total at most 8.** By (19) with n = 8 we have M(a) + M′(b) ≤ 8 + 9 = 17 for almost all a, b. So M ≤ 8 almost everywhere or M′ ≤ 8 almost everywhere, and the total is the mean of both. Hence K₁ + K₂ > 1. So the two tilted squares cannot both be small. This is why the case is easier than it looks: in a numerical search the largest total for the tilts 0.4 and 0.3 was 8.966, and for 0.7 and 0.7 it was 8.944.

**Exactly ten hits.** In Theorem 36 there are offsets with M(a) ≥ 10 and M′(b) ≥ 10. We can have M(a) = M′(b) = 10. The mean of M is T, and 9 < T ≤ √90 < 10. So M is at most 9 at some offsets and at least 10 at others. Move a around the circle. After a small change of the packing that keeps T > 9, no two ends of the intervals coincide, so M changes in steps of 1, and somewhere it goes from 9 to 10.

**The list.** Let Q₁ and Q₂ be the upright copies. A tilted square with K ≤ 1 has m, m′ ≤ 1. By (19) with equality, G − Z = 10. The rest is as in Theorem 37: the program goes through all assignments of grid lines to the ten squares with these numbers and through all ways to separate the pairs. Two upright squares are separated along an axis. For an upright and a tilted square there are the four sides of the box of the tilted one and its own four sides, for the two tilted squares the sides of both. The other inequalities are the sums on the grid lines, with K/(u + 1) for the chord of a tilted square, the area bound of Theorem 26, K₁ + K₂ ≥ 1, and Theorem 37 for the packing in which one tilted square is replaced by the upright square of side K/u inside it.

**Whole boxes of tilts.** For fixed tilts all conditions are linear. The multipliers that close a case for one pair of tilts are changed with the tilts so that the coefficients of the positions stay 0. They are tested at the centre, the corners and the middles of the sides of a box of tilts, with a safety distance of h²/2 for a box of half-width h. If this fails, the multipliers are computed at the four corners and interpolated, or, on small boxes, all inequalities are relaxed by their largest change. If this fails too, the box is halved or the case is split further. The test at finitely many points with a safety distance is not a proof with error bounds.

**Result.** The tilts are covered by 12 boxes, in 40 parts each. All parts are closed: 468 directly, and 12 after they were cut into four smaller boxes each. There were 9.9 million assignments and 125 million steps in the separation of pairs, and a billion tests of multipliers. `pair/cover.py` checks that nothing was left out. ∎

*Control.* If the two tilted squares are allowed to overlap, totals above 9 exist. For this changed problem the program found the same largest value as an independent search, 9.7036 for the tilts 0.4 and 0.3, and it closed all cases when the goal was slightly larger. The same worked on a box of tilts.

**What is left for two tilted squares.**

- A tilted square with side above 1/3. The same program works, but the lists are about ten times longer.
- A tilt below 0.2. The largest total tends to 9 there, for both tilts → 0 with a distance of the order of the square of the tilt (8.9973 for 0.1 and 0.1). Corollary 49a settles very small tilts, but without a value for t₀.


## Theorem 51 (all but four squares clearly tilted, k = 3)

**Theorem 51.** Let ten squares with disjoint interiors lie in the unit square, and let t₁ ≤ t₂ ≤ … ≤ t₁₀ be their tilts against the walls, taken in [0°, 45°].

- (a) If t₁ ≥ 11.5°, then the total is at most 3. (By hand.)
- (b) The same holds if t₁ ≥ 10.1°, or t₂ ≥ 12.4°, or t₃ ≥ 15°, or t₄ ≥ 19°, or t₅ ≥ 32°. (Computer-assisted.)

So a counterexample has at least five squares tilted by less than 32°, four by less than 19°, three by less than 15°, two by less than 12.4° and one by less than 10.1°. The one to four other squares in (b) may have any tilt, also 0.

*Setting.* Units of 1/3, so the container is [0, 3]². Suppose the total is above 9. Shrink the squares until it is exactly 9; the tilts stay. Let J ≤ 4 squares have tilts below θ. Call them *free*. The other M = 10 − J squares have tilts of at least θ. Call them *tilted*. (If fewer than J squares are below the bound for J, use the statement for the smaller number; the bounds increase with J.) Put μ = sin θ cos θ. If W is the empty area, then Σdᵢ² = 9 − W, and with Σdᵢ = 9

  (51.1) Σ(dᵢ − 0.9)² = 0.9 − W.

By Cauchy's inequality for the other nine squares (10/9)(d − 0.9)² ≤ 0.9, so all sides are at most 1.8. Take the four strips of width w ≤ 0.227 along the walls. A square that meets two opposite strips has side at least (3 − 2w)/√2 > 1.8. So every square meets at most two strips, and two only at a corner. The strips cover the area 12w − 4w².

*Area covered in one strip.* The chord of a square of side d and tilt t at height y above its lowest point is min(y/m, d/cos t, (T − y)/m) with m = sin t cos t and T = d(sin t + cos t). So a square whose lowest point has the distance y₀ < w from the wall covers in the strip the area v = the integral of this from 0 to w − y₀. In particular v ≤ ω := w²/(2μ) if t ≥ θ.

**Corner lemma.** *Let two squares with disjoint interiors in the quadrant x, y ≥ 0 both meet the strip x ≤ w and the strip y ≤ w. If the larger one has side D, then the smaller one has side at most D/(2√2) + w.*

*Proof.* Let w = 1, let s be the smaller side, and take a line that separates the squares.

*Case 1: the line falls, x/a + y/b = 1.* Let N be the square on the side of the corner and F the other one. N lies in the triangle with legs a, b, and its side q is at most ab/(a + b): if N has tilt β, c = cos β, z = sin β, then its right corner has x ≥ q(c + z), y ≥ qz and its top corner x ≥ qc, y ≥ q(c + z). Both have x/a + y/b ≤ 1. Take λ times the first and 1 − λ times the second inequality. This gives q(1/a + 1/b) ≤ 1 if c + λz ≥ 1 and z + (1 − λ)c ≥ 1, and such a λ exists since (1 − c)/z + (1 − z)/c = (c + z − 1)/(cz) ≤ 1. (β = 0 is clear.) Let φ be the angle with b = a tan φ and h the length of the hypotenuse, so h = a/cos φ. F has a point P with x ≤ 1 at distance p from the line and a point Q with y ≤ 1 at distance q from it. Along the direction of the line they are at least h − 1/cos φ − 1/sin φ + p tan φ + q cot φ apart. On the other hand, let the lowest corner of F over the line have edges at the angles β and β + 90° to the line. Then points of F at the heights p and q are at most p′ tan β + q′ cot β apart, with p′ = min(p, D cos β) and q′ = min(q, D sin β). If β ≥ φ, then q′(cot β − cot φ) ≤ 0 and p′(tan β − tan φ) ≤ D sin β. If β ≤ φ, then p′(tan β − tan φ) ≤ 0 and q′(cot β − cot φ) ≤ D cos β. So h ≤ D′ + 1/cos φ + 1/sin φ, where D′ is the side of F, and N has side at most

  h sin φ cos φ/(sin φ + cos φ) ≤ D′ sin φ cos φ/(sin φ + cos φ) + 1 ≤ D′/(2√2) + 1.

If F is the larger square, this is the claim. If N is the larger one, then s = D′ ≤ D ≤ s/(2√2) + 1. So s ≤ s/(2√2) + 1 ≤ D/(2√2) + 1.

*Case 2: the line rises, y = σ(x − x₀) with σ > 0.* Let A be the square above it and B the other one. Let A have side s_A, and lowest corner V, with edges at the angles β and β + 90°, 0 ≤ β < 90°. V has height at most 1, so its x-coordinate is at most R = x₀ + 1/σ. The left corner of A has x ≥ 0, so s_A sin β ≤ R. The right corner of A lies above the line, so s_A(sin β + cos β − sin β/σ) ≤ R. If tan β ≥ σ, use the first inequality, otherwise the second; there cos β + (1 − 1/σ) sin β is concave in β and at least σ/√(1 + σ²) at both ends β = 0 and tan β = σ. So s_A ≤ R√(1 + σ²)/σ. Exchanging the axes gives s_B ≤ σ√(1 + σ²)(1 − x₀). Divide by √(1 + σ²)/σ and by σ√(1 + σ²) and add; x₀ cancels:

  s(σ² + 1)/(σ√(1 + σ²)) ≤ 1 + 1/σ, so s ≤ (1 + σ)/√(1 + σ²) ≤ √2.

If D ≥ 4 − 2√2 = 1.17…, then √2 ≤ D/(2√2) + 1. Otherwise s ≤ D ≤ D/(2√2) + 1.

*Case 3: the line is vertical or horizontal.* The square on the wall side has side at most 1. If it is the smaller one, this is enough. If it is the larger one, s ≤ D ≤ 1. ∎

### Proof of (a)

Call the largest square at a corner its first square and all others there further squares. Each square is a further one at no more than one corner. If there are e further squares, the ten squares have at most 14 + e contacts with strips. So W ≥ 12w − 4w² − (14 + e)ω. Take w = 0.15 and θ = 11.5°, so ω < 0.0577. Consider a corner with first square of side D = 0.9 + x and s ≥ 1 further ones. They gain sω and cost at least x² plus the terms of the further ones in (51.1). If x ≤ 0.54, each further one costs at least (0.9 − D/(2√2) − 0.15)² ≥ (0.4318 − 0.3536·0.54)² > 0.058 > ω. If x > 0.54, then x² > 0.29 pays for the first further square, and all later ones have side at most 1.8/8 + 1.36w < 0.43 and cost more than 0.22 each. So further squares do not help, and W ≥ 1.8 − 0.09 − 14ω > 0.9 contradicts (51.1). ∎

### Proof of (b): four ingredients by hand

**1. At most about three contacts per wall.** Fix a height h with w < h. The squares that meet the strip at one wall and reach the height h have disjoint chords on the line at distance h from the wall. So these chords have total length at most 3. Let λ ≥ 0 be a price per length, and let g be the number with Σ(dᵢ − 0.9) = −Mg over the tilted squares, so g is given by the free sides. Then Σ(dᵢ − 0.9)² = Mg² + Σ(dᵢ − 0.9 + g)² over the tilted squares. A tilted square has at most two contacts, so each contact may be charged half of its term. With

  Φ(λ) = max of v − (d − 0.9 + g)²/2 − λ·chord, over d, t ≥ θ, y₀ ∈ [0, w],

n tilted squares and some free ones at one wall cover, after deduction of these costs, at most the smaller one of nω + Σv and nΦ(λ) + 3λ + Σ(v − λ·chord), where the sums run over the free squares at this wall. For J = 0 this says that three contacts per wall are the best case, so 12 contacts instead of 14.

**2. The corner square counts once.** Let a square of side d ≥ √2·w at a corner have the distances x₀, y₀ from its walls. It covers at least (w − x₀)(w − y₀) − (w − y₀)d sin t − (w − x₀)² tan t/2 of the common w × w square, or the same with x₀ and y₀ exchanged, depending on the sense of the tilt. This amount can be subtracted once from the two covered areas.

**3. Tilted squares fill at most about half of a strip along a line.** *Let squares with disjoint interiors lie on one side of a line, all with sides of at least d₀ and with angles in [ρ, 90° − ρ] against it, ρ ≤ 45°. Let q ≤ d₀ sin ρ. In a strip of width q along the line, over a segment of length L, they cover at most Lq/2 + (q²/4)cot ρ.*

*Proof.* The part of such a square within the distance q is a triangle, whose third side is the chord at the distance q. The other two sides rise with angles in [ρ, 90° − ρ]. The chords are disjoint. A triangle over the base x has area at most xq/2. If an end of the segment cuts a triangle, let y be its height at the cut and b the length of the base outside, on the thinner side. Then b ≤ y cot ρ, and the part inside has area at most (x − b)q/2 + b(q − y)/2 ≤ (x − b)q/2 + y(q − y)cot ρ/2 ≤ (x − b)q/2 + (q²/8)cot ρ. If the thicker side is outside, the part inside has at most the area (x − b)q/2. There are two ends. ∎

*Squares that cross the line.* Let the line contain a side of a square F, and let the segment lie on this side. A square Q disjoint from F may cross the line beyond an end of the side and reach into the strip over the segment. The boundary of Q has angles in [ρ, 90° − ρ] against the line. So at the distance x from the line, Q lies at most x·cot ρ inside, measured from this end of the side. All such squares together therefore cover at most a triangle, of area (q²/2)cot ρ, and only (z²/2)tan ρ with z = (q cot ρ − a)⁺ if the segment begins at the distance a from the end of the side.

Apply this to the two inner sides of a free square F of side D and tilt t at a corner. The angles of the tilted squares against F lie in [θ − t, 90° − (θ − t)], since all tilts are at most 45°. The part of the strip outside the wall strips has length at least L = D − (w + q sin t)/cos t. So along each inner side at least the area

  β = Lq/2 − (q²/4)cot ρ − (q²/2)cot ρ − (z²/2)tan ρ, ρ = θ − t,

is empty, or covered by free squares or by tilted squares with side below d₀ = 0.35. The third term belongs to the inner end of the side, and the fourth one to the end near the wall, where z = (q cot ρ − a)⁺ and a is the distance of the window from this end. The small squares do not matter: if g ≤ 0.2, a square with d < 0.35 covers at most d² ≤ (0.9 − g − d)², which is not more than its term in (51.1). If g > 0.2, ingredient 3 is not used.

**4. A free square closes at most one of the two inner strips.** *Let F = [0, D]², and shorten both strips by q at the inner corner: S = [D, D + q] × [0, D − q] and S′ = [0, D − q] × [D, D + q]. A convex set that meets the interiors of S and of S′ also meets the interior of F.*

*Proof.* Take (D + α, D − q − β) and (D − q − β′, D + α′) with 0 < α, α′ < q and β, β′ > 0. The segment between them crosses the line x = D at the height D + (α α′ − (q + β)(q + β′))/(α + q + β′) < D. This height is positive, so the segment enters F. ∎

So if there are r free squares besides the first ones at the corners, every first square keeps at least 2 − r of its inner strips, with L replaced by L − q if r > 0. (Then the third term of β becomes ((q cot ρ − q)⁺)²(tan ρ)/2.)

*Disjoint strips.* The strips of different corner squares must not overlap. Give every first free square a room Eᵢ ≥ Dᵢ such that Eᵢ + Eⱼ ≤ 3 − 2q for all pairs. If its extents x₀ + D(cos t + sin t) and y₀ + D(cos t + sin t) are at most Eᵢ, then its box, also with its strips, does not meet those of the others. If an extent is larger, the program gives up all strips of this square and charges it for both strips of the neighbour in this direction, and also for those of the opposite square if both extents are large enough to reach them. The distances x₀, y₀ and the tilt then also cost covered area.

*The program.* For J = 0, …, 4 the program `walls/strips.cpp` goes through all ways to place the free squares: at no wall, at one wall, or at a corner. Two free squares at the same corner must satisfy the corner lemma. For every box of sides D₁ ≥ … ≥ D_J it computes the smallest value of W from ingredients 1 to 4, with the best of several values for w, h and q, and compares it with 0.9 − Σ(Dⱼ − 0.9)² − Mg². It halves boxes until W is larger by more than 10⁻⁶. The maxima over d, t, x₀, y₀ are taken over cells, with bounds that hold for the whole cell. The arithmetic is floating point. All boxes close (`walls/log.txt`). ∎

**Limits.** For J = 5 the same estimate misses about 0.22 units of area even at 44°. There the free squares can stand side by side, and only the outer sides of the group count.

## Theorem 52 (all squares parallel, any tilt)

**Theorem 52.**

- (a) Let k ≥ 2 and let k² + 1 squares with disjoint interiors lie in the unit square, all with the same tilt t against the walls, 0 ≤ t ≤ 2·arctan(1/(4k)). Then total ≤ k.
- (b) Let k = 3. Ten squares with a common tilt t have total at most 3, **for every t**.

*Setting.* Units of 1/k. For t = 0 this is Theorem 1. Let 0 < t < 45° after a reflection, and c = cos t, s = sin t, τ = tan t, h = tan(t/2). Take the axes parallel to the squares. Then the squares are upright, and the container is a square of side k turned by t. Suppose the total T is above k².

*Lines.* For an offset (a, b) take the lines x ∈ a + ℤ and y ∈ b + ℤ. Let Vᵢ and Hᵢ be the numbers of these lines that cross the square i. The mean of ΣVᵢ over a is T > k², so there is an a with ΣVᵢ ≥ k² + 1, and in the same way a b with ΣHᵢ ≥ k² + 1. Both hold on sets of positive measure, so we may assume that no line contains a side or a corner. The square i contains VᵢHᵢ lattice points. Vᵢ and Hᵢ are both in {0, 1} if dᵢ < 1, and both at least 1 otherwise, so Vᵢ + Hᵢ ≤ 1 + VᵢHᵢ. Adding up, 2(k² + 1) ≤ k² + 1 + ΣVᵢHᵢ. **So the squares contain at least k² + 1 of the lattice points.**

*Lengths.* Vᵢ = 0 is possible only if dᵢ < 1, and Vᵢ ≥ 2 only if dᵢ ≥ 1. Since Σ(Vᵢ − 1) ≥ 0,

  (52.1) Σ(Vᵢ − 1)dᵢ ≥ Σ_{Vᵢ = 0}(1 − dᵢ) ≥ 0, and the same for H.

ΣVᵢdᵢ is the length that the squares cover on the vertical lines. So **2T is at most the sum of the chords of the container on all lines.**

*Chords.* A chord has length at most k/c = k(1 + τh), since 1/c − 1 = τh. The container has width k(c + s). If this is below k + 1, there are at most k + 1 lines in each direction. If there are k + 1, then the two outer ones have distance k and cut off two corners of the container. The distances of these lines from the two corners add up to k(c + s) − k, and the chord at distance z from a corner has length z/(sc). So the two outer chords have together the length k(c + s − 1)/(sc) = 2k/(1 + c + s) = k(1 + h²)/(1 + h). Since τ = 2h/(1 − h²), we have 1 + τh = (1 + h²)/(1 − h²) and τ − h = h(1 + h²)/(1 − h²), so this length is exactly k(1 + τh) − k(τ − h).

k lines in both directions give only k² lattice points. So there are k + 1 lines in at least one direction, and

  (52.2) 2T ≤ 2k² + 2k²τh − k(τ − h).

*(a)* The right side is at most 2k² if 2kτh ≤ τ − h, that is 4kh² ≤ h(1 + h²). This holds for h ≤ 1/(4k), and then k(c + s) ≤ k(1 + 2h) < k + 1. So T ≤ k², a contradiction.

*(b), t ≤ 11.5°.* Now k = 3 and h ≤ 0.1008, and the width 3(c + s) is below 3.54. If both directions have four lines, two pairs of outer chords occur, and

  2T ≤ 18 + 18τh − 6(τ − h) ≤ 18, since 3τh ≤ τ − h for 6h ≤ 1 + h².

Otherwise let there be three vertical and four horizontal lines, the other case being the same with the axes exchanged. *At most ten lattice points lie in the container.* A vertical line x = x₀ that meets the lower and the upper wall has points y from x₀τ to x₀τ + 3/c on it. (On the other lines the chord is even shorter than that.) If it contains four lattice points y₀, …, y₀ + 3, then x₀τ ≤ y₀ ≤ x₀τ + 3τh. For two of the three lines these ranges are disjoint modulo the lattice: x₀ differs by 1 or 2, so the ranges are shifted by τ or 2τ and have length 3τh < τ, and all of this is below 1. So only one vertical line has four lattice points, and there are at most 4 + 3 + 3 = 10.

So the squares contain all ten lattice points of the container, and one vertical line has four of them. Let P be the lowest and Q the highest one, at the vertical distances A and A′ from the lower and the upper wall. Then A + A′ ≤ 3τh.

*A saving at P.* The horizontal line through P is the lowest of the four, so it cuts off the lowest corner and ends on the right on the lower wall, at the distance A/τ from P. In the sum of the chords, the segment below P and the segment to the right of P were counted with A + A/τ. Let S be the square that contains P, and let it reach m below and r to the right of P. Its lower right corner lies in the container, so m + rτ ≤ A and m + r ≤ A/τ, since τ < 1. So if no other square meets the two segments, the covered length is smaller by A than counted. The same holds at Q with A′. If A + A′ < 3τh, the chord of this line is shorter by the difference. So

  (52.3) 2T ≤ 18 + 18τh − 3(τ − h) − 3τh.

If another square meets one of these segments, it has a side d ≤ A/τ ≤ 3h < 0.31 inside the segment, because the segment ends at the wall and at S. It meets no line of the other direction, since these have distance 1. So by (52.1) the left side of the estimate gains 1 − d > 0.69, which is more than the whole saving 3τh < 0.07. So (52.3) holds in all cases.

The right side of (52.3) is at most 18 if 5τh ≤ τ − h, that is 10h ≤ 1 + h². This holds for h ≤ 0.101, that is up to 11.5°.

*(b), t ≥ 11.5°.* This is Theorem 51 (a). ∎

**Remarks.** Part (a) also holds for k ≥ 4, where the statement for arbitrary tilts is false. The proof is by contradiction and starts from a total above k. So it does not show that the largest total is below k by some amount: the values of (52.2), (52.3) and of the linear programs in `parallel/` are bounds only for packings with ten hits in both directions.

**Corollary 52a (a common direction as reference).** Let ten squares have tilts t₁, …, t₁₀, let t be any angle and δᵢ ∈ [0°, 45°] the angle between the square i and the direction t. Then

  total ≤ 3 + Σ dᵢ(1 − 1/(cos δᵢ + sin δᵢ)).

In particular total ≤ 3(cos η + sin η) if all δᵢ ≤ η.

*Proof.* The square i contains a square of direction t and side dᵢ/(cos δᵢ + sin δᵢ). By Theorem 52 these have total at most 3. ∎

For t = 0 this was known from Theorem 1. Now the reference may be the direction of most of the squares.

**Corollary 52b (nearly parallel squares).** Let 0 < t ≤ 0.1 (5.7°), and let all tilts, in the same direction, differ from t by at most t²/9, in radians. Then the total is at most 3.

*Proof.* Units of 1/3. Let T′ be the total of the ten squares of tilt t inside the given ones, as above. We show T′ ≤ 9 − t². Suppose not, and take lines at the distance g = 1 − t²/9 instead of 1. Then the mean number of hits is above 9, so there are ten hits in both directions. As in Theorem 52, the squares contain ten points of the lattice, there are at most four lines in each direction, since 3(c + s) < 4g, and there are four in at least one. The two outer ones of four lines have the distance 3g, so their chords have together the length 3(1 + τh) − 3(τ − h) + 3(1 − g)/(sc). A square with V = 0 has d < g and one with V ≥ 2 has d ≥ g, so again Σ(V − 1)d ≥ 0, and with ε = 1 − g = t²/9

  2T′ ≤ 18 + 18τh − 3(τ − h) + 3ε/(sc)

if only one direction has four lines, and 2T′ ≤ 18 + 18τh − 6(τ − h) + 6ε/(sc) if both have. For t ≤ 0.1 we have τ − h ≥ t/2, τh ≤ 0.503t² and sc ≥ 0.99t. So the first bound is at most 18 − 1.5t + 9.06t² + 0.337t < 18 − 1.16t + 9.06t² ≤ 18 − 0.25t, and the second one is at most 18 − 3t + 9.06t² + 0.674t < 18 − 1.4t. Both are below 18 − 2t² = 18g, which contradicts T′ > 9g. So T′ ≤ 9 − t², and total ≤ (1 + t²/9)(9 − t²) < 9. ∎

## Theorem 53 (small tilted squares, any number)

By hand, for any number of tilted squares and any tilts.

**Lemma 53a (few upright squares).** Let m upright squares with disjoint interiors lie in the unit square. Then for every r = 1, 2, 3, … their total is at most ⌊(m + r²)/2⌋/r.

*Proof.* Take the lines x ∈ a + ℤ/r and y ∈ b + ℤ/r. Let Vᵢ and Hᵢ be the numbers of these lines that cross the square i. The mean of ΣVᵢ over a is r·T, where T is the total. So for some a it is at least ⌈rT⌉, and the same holds for ΣHᵢ and some b. Each of Vᵢ, Hᵢ is one of the two integers next to r·dᵢ. So both are at most 1 or both are at least 1, and Vᵢ + Hᵢ ≤ 1 + VᵢHᵢ. The square i contains VᵢHᵢ of the lattice points, and the unit square contains r² of them. So 2⌈rT⌉ ≤ m + r². ∎

The best values of r give:

| m | 9 | 8 | 7 | 6 | 5 | 4 | 3 | 2 | 1 |
|---|---|---|---|---|---|---|---|---|---|
| total at most | 3 | 8/3 | 5/2 | 7/3 | 2 | 2 | 3/2 | 1 | 1 |

**Theorem 53.** Let ten squares with disjoint interiors lie in the unit square, with sides pᵢ and uᵢ = |cos tᵢ| + |sin tᵢ|. Let S be any N of them, 2 ≤ N ≤ 5. Then there are numbers 0 ≤ mᵢ ≤ 1 for i ∉ S with

  total ≤ 3 − b_N + Σ_{i ∈ S} pᵢ + Σ_{i ∉ S} mᵢpᵢ(1 − 1/uᵢ), Σmᵢ = μ_N,

| N | 2 | 3 | 4 | 5 |
|---|---|---|---|---|
| b_N | 1/3 | 1/2 | 2/3 | 1 |
| μ_N | 8/3 | 2 | 4/3 | 1 |

*Proof.* Let M = 10 − N and F = 3 − b_N, the bound of Lemma 53a for M upright squares. Repeat the proof of Theorem 40 for the M squares outside S, in original units. Step 1 gives weights on paths of total F that cover every square with weight at least 1, because Lemma 53a bounds Σzᵢ by F. In Step 2 we have Σeᵢ = 2F, and the argument for eᵢ ≤ 1 needs only 2F ≤ M − 1, which holds for M = 5, 6, 7, 8. Step 3 gives Σ_{i ∉ S} pᵢ ≤ F + Σ(1 − eᵢ)pᵢ(1 − 1/uᵢ), and Σ(1 − eᵢ) = M − 2F = μ_N. ∎ (Random test: `code/few.py`.)

**Corollary 53b.** Let exactly N ≥ 2 of the ten squares be tilted. If the sides of the tilted squares add up to at most B_N, then total ≤ 3.

| N | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|
| B_N | 1/3 | 1/2 | 0.710 | 1 | 1.310 | 1.641 | 2 | 2.4 |

*Proof.* For N = 2 and 3 take for S the tilted squares in Theorem 53. For N ≥ 4 the areas alone are enough: if the N sides have the sum s, the total is at most s + √((10 − N)(1 − s²/N)), and this is at most 3 for s ≤ N(0.3 − √(0.1/N − 0.01)). ∎

So only N = 2 and 3 use more than the areas. The areas alone would give 0.2 and 0.441 there.

**Corollary 53c.** If every tilted square has side at most 1/6, then total ≤ 3, for any number of tilted squares and any tilts.

*Proof.* For one tilted square this is Theorem 21. For 2 ≤ N ≤ 9 we have B_N ≥ N/6. If all ten are tilted, the total is at most 10/6. ∎

So a counterexample has a tilted square with side above 1/6. Theorem 53 also allows that the other squares are tilted a little. For example the total is at most 3 if two squares, of any tilt, have sides that add up to at most 1/6, and the other eight satisfy pᵢ(1 − 1/uᵢ) ≤ 1/16.

*Other k.* With r = k the same proof gives total ≤ k for k² + 1 squares, N of them tilted, if the sides of the tilted ones add up to at most ⌊N/2⌋/k. For N = 1 this says nothing. Indeed, for k = 4 one tilted square of side 0.05 can give a total above 4 (`small/seventeen.py`).

## Theorem 54 (a line that separates a few squares)

By hand, for any number of tilted squares and any tilts. It uses only widths and areas, and it holds for every k ≥ 3, also where the conjecture is false.

A line *separates* a set of squares from the others if it meets no interior and has the set on one side and the others on the other side.

**Theorem 54.** Let k ≥ 3, and let k² + 1 squares with disjoint interiors lie in the unit square. Then total ≤ k in each of these cases:

- (a) a line parallel to a wall separates one square, or two squares, from the others;
- (b) a line in any direction separates one square from the others, and the side of this square is at least 2k/(2k² + 1).

For k = 3 the bound in (b) is 6/19 = 0.3158, a little less than 1/3.

*Proof.* (a) Let the line cut off a strip of width x. One square in the strip has side at most x, and the other k² squares have total at most k√(1 − x) ≤ k(1 − x/2). So total ≤ k − x(k/2 − 1) ≤ k.

Two squares in the strip have total at most min(2x, 1), since any two disjoint squares in the unit square have total at most 1. The other k² − 1 squares have total at most √((k² − 1)(1 − x)). For x ≥ 1/2 the sum is at most 1 + √((k² − 1)/2) ≤ k, because k² − 1 ≤ 2(k − 1)² for k ≥ 3. For x ≤ 1/2 put y = √(1 − x). Then the sum is at most 2 − 2y² + y√(k² − 1) ≤ 2 + (k² − 1)/8, which is 3 for k = 3 and 31/8 for k = 4. For k ≥ 5 the function 2 − 2y² + y√(k² − 1) increases for y ≤ 1, so it is at most √(k² − 1) < k.

(b) Let p be the side of the separated square, and A the area on its side of the line. Then total ≤ p + k√(1 − A), and this is at most k if A ≥ 2p/k − p²/k². We may assume p < 2k/(k² + 1), since otherwise the areas alone give total ≤ k. This is at most 3/5.

*The part is a triangle at a corner, with legs a and b.* A square in it has side p ≤ ab/(a + b) ≤ √(ab)/2 (proof in the corner lemma of Theorem 51). So A = ab/2 ≥ 2p². And 2p² ≥ 2p/k − p²/k² is the same as p ≥ 2k/(2k² + 1).

*The line meets two opposite walls.* Then the part is a trapezoid of height 1, or a triangle. Let a be its longer base and let the line meet the prolonged other wall at height b ≥ 1. The part lies in the triangle with legs a, b, so p ≤ ab/(a + b), that is a ≥ pb/(b − p). Its area is a(1 − 1/(2b)) ≥ p(2b − 1)/(2(b − p)). This is monotone in b, so it is at least the smaller one of its values p/(2(1 − p)) for b = 1 and p for b → ∞. If the line is parallel to the walls, the area is at least p. For p ≥ 2k/(2k² + 1) we have p/(2(1 − p)) ≥ 2p/k: for k ≥ 4 because 1/2 ≥ 2/k, and for k = 3 because p ≥ 1/4. And p ≥ 2p/k.

*The part is the unit square without a triangle at a corner.* Then A ≥ 1/2. Since p < 2k/(k² + 1), we have 2p/k − p²/k² < 2p/k < 4/(k² + 1) ≤ 2/5. ∎

**Corollary 54a (k = 3).** In a counterexample with ten squares:

- a line parallel to a wall that meets no interior has at least three squares on each side;
- no square of side 6/19 or more can be cut off from the nine others by a straight line.

Theorem 55 and its corollaries say more about such lines.

## Theorem 55 (squares in a strip)

By hand, any number of squares and any tilts. This is Theorem 1 of the repository [stanley-rectangle](https://github.com/RO-BURa/stanley-rectangle), where it is also proved in Lean. The proof below was found independently.

**Theorem 55.** Let n ≥ 2 squares with disjoint interiors and any tilts lie in a rectangle of width x and height H. Then their total is at most max((n − 1)x, H).

For n = 2 and x = H = 1 this is the known fact that two squares in the unit square have total at most 1. For n = L + 1 squares in a 1 × L rectangle it gives total ≤ L.

*Setting.* Let x = 1. Let sᵢ be the sides and T their sum. Suppose T > n − 1. We show T ≤ H. For a square of side s write its direction as an angle t ∈ [0°, 90°), c = cos t, σ = sin t, u = c + σ, v = u − 1 ≥ 0. Its box has width su ≤ 1. Put dᵢ = 1 − sᵢ. So

  dᵢ ≥ gᵢ := 1 − 1/uᵢ ≥ 0, and Σdᵢ = n − T < 1.

In particular any two sides add up to more than 1.

*Step 1: two neighbours.* Order the squares by the height of their centres. Let A and B be consecutive, B above A, with centres differing by (Δ, y), y ≥ 0. Since both boxes lie in the strip, |Δ| ≤ 1 − (s_Au_A + s_Bu_B)/2. Take a separating line. After a reflection its normal is (cos ψ, sin ψ) with 0 ≤ ψ ≤ 90°. A reflection exchanges c and σ of a square, but not u. The half width of a square in this direction is s·w/2 with w = |cos(ψ − t)| + |sin(ψ − t)| ≥ 1.

If A were on the upper side of the line, then cos ψ·|Δ| ≥ Σsw/2 ≥ Σs/2, so cos ψ ≥ Σs(1 + u cos ψ)/2 ≥ cos ψ·(s_A + s_B) > cos ψ, a contradiction. So B is on the upper side. In the same way ψ = 0 is impossible. With q = cot ψ ≥ 0 we get

  y ≥ Σsw/(2 sin ψ) − q(1 − Σsu/2).

Here w/sin ψ = qc + σ + |qσ − c|. So the overlap o = Σsu/2 − y of the two boxes in height satisfies

  o ≤ φ(q) := q − Σs·m(q), m(q) = max(qc, qu − c).

Put δ(q) = q − m(q) = min(q(1 − c), c − qv). Then φ = −q(s_A + s_B − 1) + s_Aδ_A + s_Bδ_B.

*Step 2: the inequality for pairs.* For two neighbours 1 and 2 and every q ≥ 0,

  (55.1) φ(q) ≤ d₁v₂ + d₂v₁ + (1 − d₁ − d₂)·min(v₁, v₂).

For fixed q and fixed directions both sides are affine functions of (d₁, d₂). The point (d₁, d₂) lies in the triangle d₁ ≥ g₁, d₂ ≥ g₂, d₁ + d₂ ≤ 1. So it is enough to look at its corners.

First, δ(q) ≤ v for all q: the largest value of δ is c(1 − c)/σ, and c(1 − c) ≤ σ(c + σ − 1) is the same as (1 − c)(1 − σ) ≥ 0. (For σ = 0 we have δ = 0.)

At the corner (1 − g₂, g₂) the sides are g₂ and 1 − g₂, so φ = g₂δ₁ + (1 − g₂)δ₂ ≤ g₂v₁ + (1 − g₂)v₂, which is the right side. The corner (g₁, 1 − g₁) is the same.

At the corner (g₁, g₂) the sides are 1/u₁ and 1/u₂. Let u₁ ≤ u₂. The right side is g₁v₂ + g₂v₁ + (1/u₁ + 1/u₂ − 1)v₁ = g₁u₂ ≥ g₁u₁ = v₁. With κ = c/u the left side is φ = q − Σmax(qκ, q − κ). If κ₁ + κ₂ ≥ 1, then φ ≤ 0. Otherwise let a be the square with the smaller κ and b the other one, and p = c_a/σ_a, r = c_b/σ_b. So p ≤ r and pr < 1, since κ = p/(1 + p) and κ_a + κ_b < 1. Hence p < 1. The tilt against the walls has the tangent p for a, and r or 1/r, which are both at least p, for b. So a has the smaller tilt and u_a ≤ u_b, and we may take a = 1. As a function of q, φ increases up to q = p and decreases afterwards. So

  φ ≤ p(1 − κ_a − κ_b) = p(1 − pr)/((1 + p)(1 + r)) ≤ p(1 − p)/(1 + p).

Let C ≥ S be the cosine and sine of the tilt of a, so p = S/C. Then p(1 − p)/(1 + p) ≤ C + S − 1 = v₁. Indeed C + S − 1 = S(1 + C − S)/(1 + C), and

  C(C + S)(1 + C − S) − (C − S)(1 + C) = S(2C − 2CS + 1) ≥ 0. ∎ (55.1)

*Step 3: the sum.* Number the squares from below. The boxes give H ≥ Σsⱼuⱼ − Σoᵢ, where oᵢ belongs to the squares i and i + 1. So T ≤ H follows from Σoᵢ ≤ Σsⱼvⱼ = Σvⱼ(1 − dⱼ). By (55.1)

  Σoᵢ ≤ Σⱼ vⱼ(dⱼ₋₁ + dⱼ₊₁) + Σᵢ Rᵢ(1 − dᵢ − dᵢ₊₁), Rᵢ = min(vᵢ, vᵢ₊₁),

with d₀ = d_{n+1} = 0. It remains to see

  Σᵢ Rᵢ(1 − dᵢ − dᵢ₊₁) ≤ Σⱼ vⱼ(1 − dⱼ₋₁ − dⱼ − dⱼ₊₁).

Let e = 1 − Σd > 0 and write 1 = e + Σd in all brackets. Then e has the coefficient ΣRᵢ on the left, a sum over n − 1 pairs, and Σvⱼ on the right. And d_k has on the left the sum of Rᵢ over the pairs that do not contain k, and on the right the sum of vⱼ over the squares j that are neither k nor next to k. Assign to every pair below k its lower square and to every pair above k its upper square. These are different squares, none of them k or next to k, and Rᵢ is at most their vⱼ. So the inequality holds for every coefficient. ∎

(Random tests: `code/strip.py`.)

**Corollary 55a (three columns).** If two parallel lines, parallel to a wall and meeting no interior, divide the ten squares into three nonempty parts, then total ≤ 3, for any tilts.

*Proof.* Let the parts have widths xᵢ with Σxᵢ = 1 and nᵢ squares. If some nᵢ is 1 or 2, the proof of Theorem 54 (a) applies, since it uses only the width of this part and the area 1 − xᵢ of the rest. Otherwise the numbers are 4, 3, 3 in some order. By Theorem 55 with H = 1, and since no side is larger than the width, the part with four squares has total at most min(4x₁, max(3x₁, 1)), and the parts with three squares at most min(3xᵢ, max(2xᵢ, 1)).

- If x₁ ≥ 1/3, the total is at most 3x₁ + 3x₂ + 3x₃ = 3.
- If x₁ < 1/3 and x₂, x₃ ≤ 1/2, it is at most 1 + 1 + 1.
- If x₁ < 1/3 and x₂ > 1/2, then x₃ < 1/2 − x₁, and it is at most 4x₁ + 2x₂ + 3x₃ = 2 + 2x₁ + x₃ < 5/2 + x₁ < 3. ∎

One dividing line is treated in Corollaries 57b and 57c.

## Theorem 56 (seven squares in a 2 × 3 rectangle)

**Why this rectangle.** If f(10) = 3, then seven squares with any tilts in a 2 × 3 rectangle have total at most 6: put three unit squares next to them and use units of 1/3. So this is a smaller problem that has to be true. For 2L + 1 squares in a 2 × L rectangle the statement "total ≤ 2L" is true for L = 1 (Theorem 55) and L = 2 (f(5) = 2), and false for L = 4: two rows of the known packings of 17 squares have a total above 8. For L = 3 it is open. A search with free tilts found nothing above 6, while it finds 8.0005 for L = 4 within a minute (`rect/`).

**Theorem 56.** Seven squares with disjoint interiors and any tilts in the rectangle [0, 2] × [0, 3] have total at most 6 in each of these cases:

- (a) at most one of them is tilted, or all of them by at least 19°, or six of them by at least 32° (this uses the computer-assisted Theorems 37 and 51);
- (b) a vertical line, that is one parallel to the long sides, meets no interior and has squares on both sides;
- (c) a horizontal line meets no interior and has squares on both sides;
- (d) all of them have the same tilt t ≤ 9.5°.

Without any condition the total is at most 6.419. (The area alone gives √42 = 6.481.)

*Proof.* (a) Add three upright unit squares and apply the theorems to the ten squares. The upright ones count among the squares with any tilt: one or three or four in all.

(b) Let the parts have widths x and 2 − x, and n ≤ 3 squares in the first one. The bounds are the width, the area, and Theorem 55 with H = 3.

- n = 1: total ≤ x + √(18(2 − x)) ≤ x + 6 − 3x/2 ≤ 6.
- n = 2: for x ≤ 3/2 total ≤ 2x + √(15(2 − x)) ≤ 5.875; for x ≥ 3/2 total ≤ 3 + √7.5 < 6.
- n = 3: for x ≤ 1 the three squares have total at most 3x, and the four others at most max(3(2 − x), 3) = 3(2 − x). For 1 ≤ x ≤ 3/2 both parts have total at most 3. For x ≥ 3/2 total ≤ 2x + 4(2 − x) ≤ 5.

(c) Let the parts have heights y and 3 − y. If the part of height y has one square, then total ≤ y + √(12(3 − y)) ≤ y + 6 − y = 6. For two and five, or three and four squares use Theorem 57.

(d) As in Theorem 52, turn the rectangle by t so that the squares are upright, and suppose the total T is above 6. Then for some offset the lines with distance 1 have at least seven hits in both directions, the squares contain at least seven lattice points, and 2T is at most the sum of the chords on all lines. With c = cos t, s = sin t, h = tan(t/2) the turned rectangle has the width 2c + 3s < 3 and the height 3c + 2s < 4. So there are at most three vertical and four horizontal lines. Two vertical and three horizontal lines give only six points. All chords are at most 3/c and 2/c. If there are three vertical lines, the two outer ones have together the length (2c + 3s − 2)/(sc) = (3 − 2h)/c. If there are four horizontal lines, the two outer ones have together (3c + 2s − 3)/(sc) = (2 − 3h)/c. So 2T ≤ (12 − 2h)/c, or (12 − 3h)/c, or (12 − 5h)/c. Since 1/c = (1 + h²)/(1 − h²), the largest one is at most 12 if 12h ≤ 1 + h², which holds for h ≤ 0.0839, that is t ≤ 9.5°. This contradicts T > 6.

*The general bound.* Take the labels of Theorem 39. With paths of at most two squares in G_x and at most three in G_y there would be only six labels. So there is a path of three in G_x or a path of four in G_y. The proof of (13) works for every rectangle, so Σsᵢ²(1 + mᵢ/7) ≤ 6. In the second case add θ = 0.141 times β₁ + β₄ + s₂/u₂ + s₃/u₃ ≤ 3 to the total. With Cauchy's inequality

  T ≤ 3θ + √(6(2(1 − θ)² + 2G + 3)), G = max (1 − θ/u)²/(1 + (u² − 1)/14) ≤ 0.7577,

because 0.7577·u²(1 + (u² − 1)/14) − (u − 0.141)² = (u − 1.325)²(0.054121u² + 0.143422u − 0.011371) + 0.000073u + 0.000081 (rounded coefficients) is positive. This gives T < 6.419. In the first case θ = 0.297 gives T ≤ 2θ + √(6(2(1 − θ)² + (1 − θ/√2)² + 4)) < 6.40. ∎

**What is left.** Two to six tilted squares, at least two of the seven tilted by less than 32°, and no line parallel to a wall that divides them.

**Sizes.** Suppose that seven squares in the 2 × 3 rectangle have total above 6. Then any two of them have sides with sum above 1, any three above 5/3, any four above 2 and any five above 3. So at most one square has side 1/2 or less, and at most two have side 5/9 or less. *Proof.* The other five, four, three or two squares have total at most 2·Gₙ(3/2) = 5, 13/3, 4 or 3, by the exact values from stanley-rectangle that are used in Theorem 57. ∎

**Forces.** For such a packing with the largest total Theorem 59 gives 2F_x + 3F_y > 6. So by Theorem 60 every vertical line meets at least two squares or every horizontal line meets at least two squares.

**Consequence for ten squares.** If the statement for the 2 × 3 rectangle is true, then in Corollary 57c the case of three and seven squares is settled for all widths x ≥ 1/3.

## Theorem 57 (tilted squares in small groups)

For every k, any number of tilted squares and any tilts. The proof is short, but it uses the largest totals for few squares in a rectangle.

For n ≤ 5 the largest total Gₙ(x) of n squares with any tilts in a 1 × x rectangle is known for all x ≥ 1. This is proved, with a check in Lean, in the repository [stanley-rectangle](https://github.com/RO-BURa/stanley-rectangle) (n = 3 is a theorem of H. Yang; for n = 5 and x < 6/5 it uses f(5) = 2). The values are:

| n | Gₙ(x) |
|---|---|
| 1, 2 | 1, min(x, 2) |
| 3 | x + 1/2 up to x = 3/2, then 2 up to 2, x up to 3, 3 |
| 4 | 2 up to x = 4/3, x + 2/3 up to 5/3, (x + 3)/2 up to 2, x + 1/2 up to 5/2, 3 up to 3, x up to 4, 4 |
| 5 | 2x up to x = 6/5, 2 + x/3 up to 3/2, x + 1 up to 2, then 1 + G₄(x − 1) |

For n ≥ 5 and x ≥ n − 3 the same repository proves Gₙ(x) = n − 4 + G₄(x − n + 4).

**Lemma 57a.** All these values are reached by layouts of n upright squares (squares of side 0 are allowed).

*Proof.* Let the rectangle be [0, x] × [0, 1].

- n = 2: sides 1 and min(x, 2) − 1 side by side. n = 3: for x ≤ 3/2 two squares of side 1/2 above each other and one of side x − 1/2; for 3/2 ≤ x ≤ 2 sides 1, 1/2, 1/2; for x ≥ 2 three squares in a row.
- n = 4: for x ≤ 4/3 four squares of side 1/2. For 4/3 ≤ x ≤ 5/3 sides 2/3, 1/3, 1/3 in a part of length 2/3, and one of side x − 2/3. For x ≥ 5/3 a unit square and the layout for n = 3 in the remaining (x − 1) × 1 rectangle.
- n = 5: for x ≤ 6/5 two squares of side x/2 in one row and three of side x/3 in the next. For 6/5 ≤ x ≤ 3/2 two of side 1 − x/3 and three of side x/3. For 3/2 ≤ x ≤ 2 four of side 1/2 and one of side x − 1. For x ≥ 2 a unit square and the layout for n = 4. In the same way for n > 5 and x ≥ n − 3. ∎

(`rect/layouts.py` checks the layouts for n ≤ 5 at 3,005 values with exact fractions.)

**Theorem 57.** Let k² + 1 squares with disjoint interiors and any tilts lie in the unit square. Let R₁, …, R_m be rectangles in the unit square with sides parallel to the walls and disjoint interiors, such that

- every one of the squares lies in one of the Rⱼ or does not meet its interior,
- every tilted square lies in one of the Rⱼ,
- every Rⱼ contains at most five of the squares, or n of them and its long side is at least n − 3 times its short side.

Then total ≤ k.

*Proof.* Replace the squares in every Rⱼ by the upright layout of Lemma 57a with the same number of squares. The total does not decrease. Now all squares are upright, and total ≤ k by Theorem 1. ∎

The same proof works for any rectangle instead of the unit square and any number of squares: the total is at most the largest total for upright squares. For seven squares in a 2 × 3 rectangle this is 6 (Theorem 1, with three unit squares beside it).

**Reduced counterexamples.** Call a rectangle in the unit square with sides parallel to the walls *clean* if every square lies in it or does not meet its interior. Suppose there are at most k² + 1 squares with total above k. Among the packings with the largest possible total choose one with the fewest tilted squares. (The largest total exists, since squares of side 0 are allowed and the space of packings is compact. Squares of side 0 are left out afterwards.) Call it *reduced*.

**Corollary 57d.** If total > k is possible for at most k² + 1 squares, then there is a reduced packing with total > k. It has these properties:

- (i) it has at least one tilted square;
- (ii) **no clean rectangle with at most five squares contains a tilted square**, and none with n squares whose long side is at least n − 3 times its short side;
- (iii) a clean a × b rectangle, a ≤ b, with n ≤ 5 squares has total exactly a·Gₙ(b/a);
- (iv) the box of every tilted square is entered in at least two of its four corner triangles by other squares.

*Proof.* (i) is Theorem 1. For (ii) and (iii) replace the squares in a clean rectangle by the upright layout of Lemma 57a. All other squares stay as they are, and the new packing is allowed because the rectangle was clean. Its total is at least the old one, so by the choice it is equal, which is (iii). If there was a tilted square in the rectangle, there are now fewer tilted squares, a contradiction.

(iv) By Lemma 19 every other square meets at most one of the open corner triangles of the box of a tilted square P. Suppose that at most one of these triangles is met at all. Choose the side of P at this triangle and replace P by the square P′ of Theorem 16. It is upright, has the same side, lies in the box and does not meet the triangle. So it is disjoint from all other squares. The total is the same and there are fewer tilted squares, a contradiction. ∎

**So for f(10) ≤ 3 it is enough to exclude reduced packings.** In them every tilted square is locked with at least five others: the smallest clean rectangle around it contains between six and ten squares. The conditions of all earlier theorems also hold for them, for example at least five squares are tilted by less than 32° (Theorem 51).

The known packing of 17 squares for k = 4 agrees with (ii): its tilted square lies in a group of nine squares in a 2 × 4 rectangle.

*What more values of Gₙ would give.* Suppose that for some n and all x ≥ 1 the value Gₙ(x) is reached by an upright layout. Then (ii) also holds for clean rectangles with n squares, with the same proof. If this were true for n = 6, 7, 8 and 9 (for the ratios that occur in the unit square), then only packings would be left in which the smallest clean rectangle around every tilted square contains all ten squares. For n = 9 it is false in a 1 × 2 rectangle.

**Corollary 57b (cuts).** Lines are parallel to a wall and meet no interior. Ten squares in the unit square have total at most 3 if a line divides them into five and five, or if a line divides them and the part with more squares is divided again by a line inside this part. Seven squares in a 2 × 3 rectangle have total at most 6 if any line divides them.

*Proof.* If one of the parts of the unit square has one or two squares, use Theorem 54. If the second line is parallel to the first one, use Corollary 55a. For the 2 × 3 rectangle and a part with one square see Theorem 56. In all other cases every part has at most five squares, and Theorem 57 applies, except for 3 | 7 where the seven are divided into one and six.

In this case let x be the width of the part with three squares, h the height of the part with one square, and W = 1 − x. For x ≥ 3/7 see the proof of Corollary 57c. For 1/3 ≤ x < 3/7 the three have total at most 1 by Theorem 55, and the seven at most h + √(6W(1 − h)) ≤ 1 + 6W/4. So total ≤ 2 + 3(1 − x)/2 ≤ 3. For x < 1/3 the three have total at most 3x, and h + √(6W(1 − h)) decreases in h, since √(6W) > 2. So total ≤ 3x + √(6(1 − x)), which increases for x ≤ 1/3 and is 3 at x = 1/3. ∎

**Corollary 57c (one line).** Let a line parallel to a wall divide a counterexample into two parts. Then the parts have three and seven, or four and six squares. The larger part cannot be divided again by a line parallel to a wall. The width x of the smaller part satisfies

| squares | x between |
|---|---|
| 3 and 7 | 2/9 and 3/7 |
| 4 and 6 | 0.2034 and 0.4853, x ≠ 1/3 |

*Proof.* The larger part, with m squares, has total at most √(m(1 − x)). For 3 and 7: if x ≤ 2/9, then total ≤ 3x + √(7(1 − x)) ≤ 3. If 3/7 ≤ x ≤ 1/2, it is at most 1 + 2. If x ≥ 1/2, it is at most 2x + √(7(1 − x)) ≤ 2.875. For 4 and 6: if x ≤ 0.2034, then 4x + √(6(1 − x)) ≤ 3. For x = 1/3 the bound is 1 + 2. For 2/5 ≤ x ≤ 1/2 it is 1 + x/2 + √(6(1 − x)), and this is at most 3 for x ≥ 6√2 − 8 = 0.4852…. For 1/2 ≤ x ≤ 3/4 it is (1 + 3x)/2 or 1 + 2x/3 plus the same root, which decreases and is 2.99 at x = 1/2. For x ≥ 0.714 the areas are enough. ∎

**Corollary 57e (what is missing for one line).** Consider the three statements

- (a) G₆(70/41) ≤ 3,
- (b) G₆(4/3) ≤ 8/3, that is, six squares in a 3 × 4 rectangle have total at most 8,
- (c) G₇(3/2) ≤ 3, that is, seven squares in a 2 × 3 rectangle have total at most 6 (Theorem 56).

If (a) holds, then in the case of four and six squares x < 1/3. If (c) holds, three and seven squares are impossible. If all three hold, then no line parallel to a wall divides a counterexample into two parts.

(a) and (b) are Theorems 13 and 14 of the repository [stanley-rectangle](https://github.com/RO-BURa/stanley-rectangle) (hand proofs and a check of 182 and 3681 cases in exact fractions, not in Lean). So **four and six squares are impossible, and a line parallel to a wall can only divide a counterexample into three and seven squares.** (c) is open.

The proofs of (a) and (b) were read again for this repository. Their case check was repeated, the completeness of the lists of graphs was confirmed with a second program and another SAT solver, and a search for packings that violate the lemmas found none. This is not an outside review.

*Proof.* Gₙ increases, and Gₙ(y)/y decreases, since a 1 × y rectangle with y > y₀ fits in the 1 × y₀ rectangle enlarged by y/y₀. The larger part has total (1 − x)·Gₙ(y) with y = 1/(1 − x).

Let (a) hold. Then G₆(y) ≤ 3 for y ≤ 70/41, and G₆(y) ≤ 123y/70 ≤ (3y + 1)/2 for 70/41 ≤ y ≤ 35/18. The second bound also holds for 5/3 ≤ y ≤ 70/41, since it is at least 3 there. For 1/3 ≤ x ≤ 2/5 the four squares have total at most 3x, so together at most 3x + 3(1 − x) = 3. For 2/5 ≤ x ≤ 0.4853 they have at most 1 + x/2, and y < 35/18, so the six have at most (3 + (1 − x))/2 = 2 − x/2. Together at most 3. So x < 1/3 by Corollary 57c.

Let (b) hold. If x ≤ 1/4, then y ≤ 4/3, and the total is at most 4x + 8(1 − x)/3 = 8/3 + 4x/3 ≤ 3. If 1/4 ≤ x ≤ 1/3, then G₆(y) ≤ 2y, and the total is at most 1 + 2.

Let (c) hold. If x ≤ 1/3, then y ≤ 3/2, and the total is at most 3x + 3(1 − x) = 3. If 1/3 ≤ x ≤ 3/7, then G₇(y) ≤ 2y, and the three squares have at most 1 by Theorem 55. The total is at most 1 + 2. The rest is Corollaries 57b and 57c. ∎

**Six squares in a clean rectangle.** By the same two theorems G₆(y) = 2y for 4/3 ≤ y ≤ 3/2 and G₆(y) = 3 for 3/2 ≤ y ≤ 70/41, and six upright squares of side y/3 or 1/2 reach this. So Corollary 57d (ii) and (iii) also hold for clean rectangles with six squares whose sides have a ratio between 4/3 and 70/41, with the same proof.

## Theorem 58 (why a tilted square cannot turn back)

By hand, for every k, for rectangles too, and for any number of squares. It describes packings with the largest possible total near a tilted square whose neighbours are upright.

Let P be a square with side K, centre z₀ and tilt t, 0 < t < 45°, c = cos t, s = sin t (for a tilt in the other direction reflect everything). Number its sides so that the outer normals are n₁ = (c, s), n₂ = (−s, c), n₃ = −n₁, n₄ = −n₂. On side j measure positions e from the middle of the side, positive in the direction counterclockwise around P, so −K/2 ≤ e ≤ K/2. Say that a neighbour *presses* side j at e if one of its corners lies on this side at the position e, and let e_j be the largest such position (e_j = −∞ if no corner lies on side j).

**Theorem 58.** Let a packing have the largest total for its number of squares, and let P be a tilted square of it that touches only upright squares and walls. Then one of these holds:

- (A) two opposite sides are pressed, with e₁ + e₃ ≥ 0 or e₂ + e₄ ≥ 0;
- (B) some side is pressed at a position e ≥ (K/2)·tan(45° − t), that is at a distance of at most K·s/(c + s) from its end.

*Proof.* Suppose neither holds. We turn P clockwise by a small angle δ, so towards the upright position, and move its centre by δd for a suitable vector d. We show that then P touches nothing any more. So P can grow, and the total was not the largest one.

A square or wall Q that touches P is separated from P by the line of a side of Q or of a side of P. In the first case this line is parallel to an axis, because Q is upright. The half width of P in the directions of the axes is K(c + s)/2. It changes by −δK(c − s)/2 + O(δ²). So Q is still disjoint from P, with a gap of order δ, if

  (58.1) |d_x| < K(c − s)/2 and |d_y| < K(c − s)/2.

In the second case, if no line of the first kind separates them, a corner of Q lies on a side j of P, at the position e: Q is upright and P is not, so they do not touch along a segment. The corner is the point z₀ + (K/2)n_j + eτ_j, where τ_j is n_j turned by 90° counterclockwise. After the turn the normal is n_j − δτ_j + O(δ²). So the corner has the distance K/2 − δe − δ(n_j·d) + O(δ²) from the new centre in the direction of the new normal. There is a gap of order δ if

  (58.2) n_j·d < −e.

Write d = αn₁ + βn₂. Then (58.2) for all pressed sides says e₃ < α < −e₁ and e₄ < β < −e₂. Since (A) does not hold, both intervals are not empty. The square |α|, |β| < w with w = K(c − s)/(2(c + s)) = (K/2)tan(45° − t) lies in the region (58.1). Since (B) does not hold, all e_j are below w, so both intervals meet (−w, w): if e₃ < −e₁, e₃ < w and −e₁ > −w, then (e₃, −e₁) and (−w, w) have a common point. So there is a d that satisfies all conditions. Squares that do not touch P stay away from it for small δ. ∎

**Example.** In the packings of nine squares in a 2 × 4 rectangle with total 8.0005 the tilted square has K = 0.560 and t = 0.141. Two adjacent sides are pressed, one at 0.435K and the other one at −0.016K. Here (K/2)tan(45° − t) = 0.376K. So this is case (B): one neighbour holds P close to the end of a side. (The packing is in `rect/packings_2x4.txt`.)

**What (B) looks like.** Let side 1 be pressed at the distance a ≤ K·s/(c + s) from its upper end, which is the highest corner of P. Then the corner of the neighbour lies only a·c ≤ K·sc/(c + s) below the top of P. So P stands under a small step: to the right of the highest corner of P the ceiling is lower by at most this amount, about K·t for small t.

**For reduced packings** (Corollary 57d) this adds to (iv): if a tilted square touches only upright squares and walls, then not only is its box entered at two corners, but it is held as in (A) or (B). Theorem 59 is the general statement, for tilted squares that touch each other too.

## Theorem 59 (balance of forces)

By hand, for any number of squares and any tilts, in a rectangle [0, W] × [0, H]. This is the first order condition for the largest total, written as a balance of forces between touching squares.

**Setting.** Take a packing with sides sᵢ > 0, centres zᵢ and tilts tᵢ. For a unit vector n let hᵢ(n) = (|cos ψ| + |sin ψ|)/2, where ψ is the angle between n and a side of the square i. So the square reaches the distance sᵢhᵢ(n) from its centre in the direction n. For every pair of touching squares choose one line that separates them and contains a side of one of them, and let n be its unit normal from i to j. The *contacts* are these pairs with their normals, and all pairs of a square and a wall that it touches, with n = (±1, 0), (0, ±1). A *turning group* is a connected set of tilted squares, where two squares are joined if they touch and have the same tilt (up to multiples of 90°).

**Theorem 59.** Let the packing have the largest total T for its number of squares. Then for every choice of the separating lines there are numbers f ≥ 0, one for every contact (*forces*), such that

- (1) for every square the forces add up to zero: Σ ±f·n = 0, with + if n points away from the square;
- (2) for every square i: Σf·hᵢ(n) = 1, the sum over its contacts;
- (3) for every turning group the torque is zero: if g is the function in (59.1) for a contact, then Σf·∂g/∂t = 0, where all squares of the group turn together by t;
- (4) T = W·F_x + H·F_y, where F_x is the total force on the right wall and F_y the one on the upper wall.

*Proof.* The contacts are the inequalities

  (59.1) g = sᵢhᵢ(n) + sⱼhⱼ(n) − n·(zⱼ − zᵢ) ≤ 0, and for a wall g = sᵢhᵢ(n) + n·zᵢ − b ≤ 0,

with b = W, 0, H, 0. All are equalities in the packing. If n belongs to a side of a tilted square, it turns with this square. Consider the variables zᵢ, sᵢ and one angle for every turning group. Every small change of them that keeps all inequalities (59.1) gives a packing again, since squares that do not touch stay apart. So Σsᵢ is largest at the given point under the constraints g ≤ 0.

The functions g are smooth there. The function hᵢ(n) has a corner only if n is parallel to a side of the square i. If n belongs to i itself, the angle does not change. If n belongs to another tilted square j, then i and j have the same tilt and touch, so they turn together. If i is upright, then either n belongs to an upright square or a wall and stays fixed, or n belongs to a tilted square and is not parallel to an axis.

If all sides shrink and nothing else changes, all g decrease at a positive rate, since hᵢ ≥ 1/2. So the constraint qualification of Mangasarian and Fromovitz holds, and by the theorem of Karush, Kuhn and Tucker there are f ≥ 0 with ∇Σsᵢ = Σf·∇g. The derivatives with respect to zᵢ, sᵢ and the angles are (1), (2) and (3). For (4) multiply the equations g = 0 by f and add them. The terms with zᵢ cancel by (1), the terms with sᵢ give Σsᵢ by (2), and the walls give Σf·b = W·F_x + H·F_y. ∎

**Example.** For the nine squares in the 2 × 4 rectangle with total 8.0005 such forces exist: the equations hold up to 0.0001 for the rounded packing, and (4) gives 8.00052.

**What this gives.** A packing with tilted squares can only be the best one if the forces are balanced *with torque*. This is one more equation for every turning group. Together with Corollary 57d: for f(10) ≤ 3 it is enough to exclude packings of ten squares in the unit square that are reduced and balanced.

**What a search found (no proof).** For ten squares in the unit square a search of about 27 minutes with one to five tilted squares, and free tilts up to 45°, stopped at 218 packings with a tilted square and total above 2.8. Most of them are not balanced, so they are not local maxima. Among those that are balanced up to 0.03 and in which a tilted square is locked with at least five others (Corollary 57d) the largest total was **2.930**. So there may be a real gap below 3, while in a 2 × 4 rectangle all eleven packings found with total above 8 are locked and balanced. (`rect/forces.py`, with examples.)

## Theorem 60 (how many squares every line must meet)

By hand, from Theorem 59, for any number of squares and any tilts. Let ⌈·⌉ mean rounding up.

**Theorem 60.** Let a packing in [0, W] × [0, H] have the largest total for its number of squares, with forces as in Theorem 59. Put p = ⌈F_x⌉ and q = ⌈F_y⌉. Then

- (i) every vertical line x = c, 0 < c < W, meets at least p squares, and every horizontal line at least q squares;
- (ii) at least p squares touch the left wall and at least p the right wall, at least q the lower wall and at least q the upper wall;
- (iii) Σuᵢsᵢ ≥ pW and Σuᵢsᵢ ≥ qH, where uᵢ = cos tᵢ + sin tᵢ.

*Proof.* Choose a common point for every contact. Take a vertical line that contains no such point and no side or corner of a square, and add the horizontal components of the forces on all squares and parts of squares left of it. By (1) of Theorem 59 the squares entirely on the left contribute 0. So F_x is the sum, over the squares i that meet the line, of the numbers Rᵢ, where Rᵢ is the horizontal force that acts on i at contact points left of the line. (Forces between two squares cancel if their common point is on the left, and the left wall gives F_x, which equals the force on the right wall.) The forces on i add up to zero, so Rᵢ is at most half the sum of all f·|n_x| on i. Since |n_x| ≤ 1 ≤ 2hᵢ(n), (2) of Theorem 59 gives Rᵢ ≤ Σf·hᵢ(n) = 1. So at least F_x squares meet the line. For the remaining lines, finitely many, move the line a little: a square that meets all lines close to it on one side meets it too, since squares are closed. This is (i).

For (ii) let f be the force between the left wall and a square i. The other forces on i have horizontal components with sum f, so as before 2f ≤ Σf·|n_x| ≤ 2, and f ≤ 1. The forces on this wall add up to F_x.

For (iii) integrate (i) over the line. The box of the square i has side uᵢsᵢ. ∎

**Corollary 60a.** Suppose that at most k² + 1 squares have total > k in the unit square. Then for the packing with the largest total p + q ≥ k + 1. For k = 3 there are, up to a reflection in a diagonal, only these cases:

| | every vertical line meets | every horizontal line meets | squares at the left and at the right wall |
|---|---|---|---|
| 1 | at least 2 | at least 2 | at least 2 each |
| 2 | at least 3 | at least 1 | at least 3 each |
| 3 | at least 4 | | at least 4 each |

In case 3 the tilted squares have total more than 2.

*Proof.* F_x + F_y is the total by (4) of Theorem 59, so p + q ≥ F_x + F_y > k, and p + q is an integer. In case 2, F_y > 0 since otherwise F_x > 3. In case 3, Σuᵢsᵢ ≥ 4 by (iii), and Σsᵢ ≤ 3.1440 by Corollary 39a. So Σ(uᵢ − 1)sᵢ ≥ 0.856, and uᵢ − 1 ≤ √2 − 1. ∎

In the 2 × 4 rectangle the packing with total 8.0005 has F_x = 3.51 and F_y = 0.24, and every vertical line meets at least four squares.

