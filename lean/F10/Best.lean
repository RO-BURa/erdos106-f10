/- Theorem 14: one tilted square, total at most k + (2/3)(√2 - 1)/k. -/
import F10.Area
import F10.Gain
namespace F10
open Finset
variable {ι : Type} [Fintype ι] {x y d : ι → ℝ} {x₀ y₀ p c s : ℝ}

theorem ov_le (f : Bool) {x d X w : ℝ} (h : 0 < ov x d X w) : ov x d X w ≤ depth f X w x d ∧ ov x d X w ≤ d := by
  unfold ov at h ⊢
  rcases max_cases 0 (min (x + d) (X + w) - max x X) with ⟨e, _⟩ | ⟨e, _⟩
  · rw [e] at h; exact absurd h (lt_irrefl _)
  · rw [e]
    have a1 := min_le_left (x + d) (X + w); have a2 := min_le_right (x + d) (X + w)
    have b1 := le_max_left x X; have b2 := le_max_right x X
    refine ⟨?_, by linarith⟩
    cases f <;> simp only [depth, Bool.false_eq_true, ite_false, ite_true] <;> linarith

theorem ov_out {x d X w : ℝ} (h : x + d ≤ X ∨ X + w ≤ x) : ov x d X w = 0 := by
  unfold ov
  have a1 := min_le_left (x + d) (X + w); have a2 := min_le_right (x + d) (X + w)
  have b1 := le_max_left x X; have b2 := le_max_right x X
  refine max_eq_left ?_
  rcases h with h | h <;> linarith

/-- inequality (5): from gains at the corners to the total -/
theorem from_gains {k : ℕ} (hk : 0 < k) (H : OneTilted x y d x₀ y₀ p c s) (hc : Fintype.card ι = k ^ 2) {Γ : ℝ} (G : Good (k * p * s) (k * p * c) Γ) :
    2 * k * ∑ i, d i + (k * p * (c + s)) ^ 2 ≤ 2 * k ^ 2 + 4 * Γ := by
  classical
  have K : (0:ℝ) < k := by exact_mod_cast hk
  have U := H.uprights
  obtain ⟨b0, b1, b2, b3⟩ := bounds H.hp H.unit H.hc.le H.hs.le H.insideP
  have w0 : 0 < p * (c + s) := mul_pos H.hp (add_pos H.hc H.hs)
  obtain ⟨X, hX⟩ : ∃ X, X = x₀ - p * (c + s) / 2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = y₀ - p * (c + s) / 2 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = p * (c + s) := ⟨_, rfl⟩
  have en := H.enters
  have ar := U.area (X := X) (Y := Y) (w := w) (by rw [hw]; exact w0.le) (by rw [hX]; exact b0) (by rw [hX, hw]; linarith) (by rw [hY]; exact b2) (by rw [hY, hw]; linarith)
  rw [← hw] at w0
  rw [← hX, ← hY, ← hw] at en
  generalize hu : (fun i => x i - d i / 2) = u at *
  generalize hv : (fun i => y i - d i / 2) = v at *
  have hu' : ∀ i, x i - d i / 2 = u i := fun i => by rw [← hu]
  have hv' : ∀ i, y i - d i / 2 = v i := fun i => by rw [← hv]
  simp only [hu', hv'] at en ar
  -- the gain of square i
  obtain ⟨Gi, hG⟩ : ∃ Gi : ι → ℝ, Gi = fun i => k ^ 2 * (ov (u i) (d i) X w * ov (v i) (d i) Y w) - (k * d i - 1) ^ 2 := ⟨_, rfl⟩
  have cl : ∀ i, ∃ q : Bool × Bool, 0 < Gi i → At q.1 q.2 X Y p c s (u i) (v i) (d i) ∧ 0 < k * depth q.1 X w (u i) (d i) ∧ 0 < k * depth q.2 Y w (v i) (d i) ∧
      Gi i ≤ gain (k * depth q.1 X w (u i) (d i)) (k * depth q.2 Y w (v i) (d i)) (k * d i) := by
    intro i
    have ox := ov_nonneg (u i) (d i) X w; have oy := ov_nonneg (v i) (d i) Y w
    rcases en i with h | ⟨fx, fy, h⟩
    · refine ⟨(false, false), fun g => ?_⟩
      have : ov (u i) (d i) X w * ov (v i) (d i) Y w = 0 := by
        rcases h with h | h | h | h
        · rw [ov_out (.inl h), zero_mul]
        · rw [ov_out (.inr h), zero_mul]
        · rw [ov_out (x := v i) (.inl h), mul_zero]
        · rw [ov_out (x := v i) (.inr h), mul_zero]
      rw [hG] at g; beta_reduce at g; rw [this] at g
      linarith [sq_nonneg (k * d i - 1)]
    · refine ⟨(fx, fy), fun g => ?_⟩
      have pp : 0 < ov (u i) (d i) X w * ov (v i) (d i) Y w := by
        rw [hG] at g; beta_reduce at g
        have : 0 < (k:ℝ) ^ 2 * (ov (u i) (d i) X w * ov (v i) (d i) Y w) := by linarith [sq_nonneg (k * d i - 1)]
        exact pos_of_mul_pos_right this (by positivity)
      have px : 0 < ov (u i) (d i) X w := pos_of_mul_pos_left pp oy
      have py : 0 < ov (v i) (d i) Y w := pos_of_mul_pos_right pp ox
      obtain ⟨x1, x2⟩ := ov_le fx px
      obtain ⟨y1, y2⟩ := ov_le fy py
      refine ⟨h, mul_pos K (by linarith), mul_pos K (by linarith), ?_⟩
      rw [hG]; unfold gain
      have m1 : k * ov (u i) (d i) X w ≤ min (k * depth fx X w (u i) (d i)) (k * d i) := le_min (mul_le_mul_of_nonneg_left x1 K.le) (mul_le_mul_of_nonneg_left x2 K.le)
      have m2 : k * ov (v i) (d i) Y w ≤ min (k * depth fy Y w (v i) (d i)) (k * d i) := le_min (mul_le_mul_of_nonneg_left y1 K.le) (mul_le_mul_of_nonneg_left y2 K.le)
      have := mul_le_mul m1 m2 (mul_pos K py).le ((mul_pos K px).le.trans m1)
      linarith
  choose q hq using cl
  have each : ∀ e : Bool × Bool, ∑ i ∈ univ.filter (fun i => q i = e), Gi i ≤ Γ := by
    intro e
    have r1 : ∑ i ∈ univ.filter (fun i => q i = e), Gi i ≤ ∑ i ∈ univ.filter (fun i => q i = e ∧ 0 < Gi i), Gi i := by
      rw [sum_filter, sum_filter]
      refine sum_le_sum fun i _ => ?_
      by_cases h1 : q i = e <;> by_cases h2 : 0 < Gi i <;> simp [h1, h2]
      exact not_lt.1 h2
    refine r1.trans ?_
    have r2 : ∑ i ∈ univ.filter (fun i => q i = e ∧ 0 < Gi i), Gi i ≤ ∑ i ∈ univ.filter (fun i => q i = e ∧ 0 < Gi i),
        gain (k * depth e.1 X w (u i) (d i)) (k * depth e.2 Y w (v i) (d i)) (k * d i) := by
      refine sum_le_sum fun i hi => ?_
      rw [mem_filter] at hi; obtain ⟨_, rfl, h2⟩ := hi; exact (hq i h2).2.2.2
    refine r2.trans ?_
    have sepx : ∀ f : Bool, ∀ i j, u i + d i ≤ u j ∨ u j + d j ≤ u i →
        k * depth f X w (u i) (d i) ≤ k * depth f X w (u j) (d j) - k * d j ∨ k * depth f X w (u j) (d j) ≤ k * depth f X w (u i) (d i) - k * d i := by
      intro f i j h
      rw [← mul_sub, ← mul_sub, mul_le_mul_iff_right₀ K, mul_le_mul_iff_right₀ K]
      cases f <;> simp only [depth, Bool.false_eq_true, ite_false, ite_true]
      · exact h.imp (fun h => by linarith) (fun h => by linarith)
      · exact h.symm.imp (fun h => by linarith) (fun h => by linarith)
    have sepy : ∀ f : Bool, ∀ i j, v i + d i ≤ v j ∨ v j + d j ≤ v i →
        k * depth f Y w (v i) (d i) ≤ k * depth f Y w (v j) (d j) - k * d j ∨ k * depth f Y w (v j) (d j) ≤ k * depth f Y w (v i) (d i) - k * d i := by
      intro f i j h
      rw [← mul_sub, ← mul_sub, mul_le_mul_iff_right₀ K, mul_le_mul_iff_right₀ K]
      cases f <;> simp only [depth, Bool.false_eq_true, ite_false, ite_true]
      · exact h.imp (fun h => by linarith) (fun h => by linarith)
      · exact h.symm.imp (fun h => by linarith) (fun h => by linarith)
    have sep : ∀ i ∈ univ.filter (fun i => q i = e ∧ 0 < Gi i), ∀ j ∈ univ.filter (fun i => q i = e ∧ 0 < Gi i), i ≠ j →
        (k * depth e.1 X w (u i) (d i) ≤ k * depth e.1 X w (u j) (d j) - k * d j ∨ k * depth e.1 X w (u j) (d j) ≤ k * depth e.1 X w (u i) (d i) - k * d i) ∨
        (k * depth e.2 Y w (v i) (d i) ≤ k * depth e.2 Y w (v j) (d j) - k * d j ∨ k * depth e.2 Y w (v j) (d j) ≤ k * depth e.2 Y w (v i) (d i) - k * d i) :=
      fun i _ j _ hij => (U.sep i j hij).imp (sepx _ i j) (sepy _ i j)
    have kk : (0:ℝ) < k * (k * p) := mul_pos K (mul_pos K H.hp)
    by_cases ex : xor e.1 e.2 = true
    · refine corner_gain G.symm _ _ _ _ (fun i hi => ?_) sep
      rw [mem_filter] at hi; obtain ⟨_, rfl, h2⟩ := hi
      obtain ⟨a1, a2, a3, a4⟩ := hq i h2
      refine ⟨mul_pos K (U.pos i), a2, a3, ?_, lt_of_lt_of_le h2 a4⟩
      unfold At at a1; rw [← hw, ite_eq_left ex] at a1
      have := mul_le_mul_of_nonneg_left a1 kk.le; linarith
    · refine corner_gain G _ _ _ _ (fun i hi => ?_) sep
      rw [mem_filter] at hi; obtain ⟨_, rfl, h2⟩ := hi
      obtain ⟨a1, a2, a3, a4⟩ := hq i h2
      refine ⟨mul_pos K (U.pos i), a2, a3, ?_, lt_of_lt_of_le h2 a4⟩
      unfold At at a1; rw [← hw, ite_eq_right ex] at a1
      have := mul_le_mul_of_nonneg_left a1 kk.le; linarith
  have all : ∑ i, Gi i ≤ 4 * Γ := by
    rw [← sum_fiberwise univ q Gi]
    have := sum_le_sum fun e (_ : e ∈ (univ : Finset (Bool × Bool))) => each e
    refine this.trans (le_of_eq ?_)
    simp
  have cd : (Fintype.card ι : ℝ) = k ^ 2 := by exact_mod_cast hc
  have ex : ∑ i, Gi i = k ^ 2 * ∑ i, ov (u i) (d i) X w * ov (v i) (d i) Y w - k ^ 2 * ∑ i, d i ^ 2 + 2 * k * ∑ i, d i - k ^ 2 := by
    rw [hG, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    have : ((k:ℝ) ^ 2) = ∑ _i : ι, (1:ℝ) := by simp [cd]
    conv_rhs => rw [this]
    rw [← this, ← cd]
    have h1 : (Fintype.card ι : ℝ) = ∑ _i : ι, (1:ℝ) := by simp
    conv_rhs => arg 2; rw [h1]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [cd]; ring
  rw [ex] at all
  have ar' := mul_le_mul_of_nonneg_left ar (show (0:ℝ) ≤ k ^ 2 by positivity)
  have e2 : (k * p * (c + s)) ^ 2 = k ^ 2 * w ^ 2 := by rw [hw]; ring
  rw [e2]; linarith

omit [Fintype ι] in
/-- a smaller P with the same centre and tilt -/
theorem OneTilted.shrink (H : OneTilted x y d x₀ y₀ p c s) {q : ℝ} (q0 : 0 < q) (hq : q ≤ p) : OneTilted x y d x₀ y₀ q c s := by
  have sub : openSquare x₀ y₀ q c s ⊆ openSquare x₀ y₀ p c s := fun z hz => ⟨lt_of_lt_of_le hz.1 (by linarith), lt_of_lt_of_le hz.2 (by linarith)⟩
  exact ⟨q0, H.hc, H.hs, H.unit, H.hd, fun z hz => H.insideP z (sub hz), H.inside, H.disj, fun i => (H.disjP i).mono_right sub⟩

theorem two_of {a b : ℝ} (a0 : 0 < a) (b0 : 0 < b) (h : a ^ 2 + b ^ 2 ≤ 2.79) (m : a * b ≤ 1.395) : Two a b := by
  have b1 : b ≤ 1.671 := by nlinarith
  have q1 : 0 ≤ b * (1.671 - b) := mul_nonneg b0.le (by linarith)
  unfold Two
  have q2 := mul_nonneg a0.le q1
  have q3 := mul_le_mul_of_nonneg_left m a0.le
  have ab := mul_pos a0 b0
  rcases le_total b 1.2 with g | g
  · have := mul_nonneg ab.le (show 0 ≤ 1.2 - b by linarith)
    have := mul_nonneg a0.le (show 0 ≤ 1.2 - b by linarith)
    linarith
  · have a1 : a ≤ 1.17 := by nlinarith
    have := mul_nonneg a0.le (show 0 ≤ 1.671 - b by linarith)
    linarith

/-- up to p = √2/k -/
theorem small {k : ℕ} (hk : 0 < k) (H : OneTilted x y d x₀ y₀ p c s) (hc : Fintype.card ι = k ^ 2) (hK : (k * p) ^ 2 ≤ 2) :
    2 * k * ∑ i, d i + (k * p) ^ 2 + (k * p) ^ 2 * (c * s) ≤ 2 * k ^ 2 := by
  have K : 0 < k * p := mul_pos (by exact_mod_cast hk) H.hp
  have a0 := mul_pos K H.hs; have b0 := mul_pos K H.hc
  have un := H.unit
  have G : Good (k * p * s) (k * p * c) ((k * p * s) * (k * p * c) / 4) := by
    have q : (k * p * s) ^ 2 + (k * p * c) ^ 2 ≤ 2 := by
      have : (k * p * s) ^ 2 + (k * p * c) ^ 2 = (k * p) ^ 2 * (c ^ 2 + s ^ 2) := by ring
      rw [this, un, mul_one]; exact hK
    generalize k * p * s = a at *
    generalize k * p * c = b at *
    have m : a * b ≤ 1 := by linarith [sq_nonneg (a - b)]
    have ab := mul_pos a0 b0
    have q' : b ^ 2 + a ^ 2 ≤ 2 := by linarith
    have ex : ∀ {a b : ℝ}, 0 < a → a ^ 2 + b ^ 2 ≤ 2 → a * (8 * b + a * b - 12) ≤ 0 := by
      intro a b a0 q
      refine mul_nonpos_of_nonneg_of_nonpos a0.le ?_
      nlinarith [sq_nonneg (6 * a - b), sq_nonneg (35 * b - 48)]
    refine ⟨a0, b0, by linarith, ?_, two_of a0 b0 (by linarith) (by linarith), two_of b0 a0 (by linarith) (by linarith), le_rfl, ?_, ?_⟩
    · by_contra z; rw [not_le] at z
      have := mul_self_lt_mul_self (add_pos a0 b0).le z
      have := mul_le_mul_of_nonneg_left m ab.le
      linarith [sq_nonneg (a - b)]
    · have := ex a0 q; linarith
    · have := ex b0 q'; linarith
  have := from_gains hk H hc G
  have e : (k * p * (c + s)) ^ 2 = (k * p) ^ 2 + 2 * ((k * p) ^ 2 * (c * s)) := by
    have : (k * p * (c + s)) ^ 2 = (k * p) ^ 2 * (c ^ 2 + s ^ 2) + 2 * ((k * p) ^ 2 * (c * s)) := by ring
    rw [this, un, mul_one]
  rw [e] at this; linarith

theorem half_large {K u m : ℝ} (K0 : 0 < K) (KU : K < 1.67) (u1 : 1 < u) (um : u ^ 2 = 1 + 2 * m) (m1 : m ≤ 0.394) : 2 * K * m ≤ u := by
  have m0 : 0 < m := by nlinarith
  have h1 := mul_le_mul_of_nonneg_right KU.le m0.le
  have u2 : u ≤ 1.3372 := by by_contra q; rw [not_le] at q; nlinarith
  have := mul_nonneg (sub_nonneg.2 u1.le) (sub_nonneg.2 u2)
  linarith

theorem ex_large {a b r : ℝ} (rl : 1.4142 < r) (ru : r < 1.4143) (a0 : 0 < a) (b0 : 0 < b) (sq : a ^ 2 + b ^ 2 ≤ 2.789) (M0 : 0.5 ≤ a * b) (M1 : a * b ≤ 1.1) :
    a * (8 * b + a * b - 12) ≤ 4 * (3 * a + 4 * b) * (a * b / 2 - (r - 1) / 6 - a * b / 4) := by
  have b1 : b ≤ 1.6701 := by by_contra q; rw [not_le] at q; nlinarith
  have l : 0.1117 * (a * b) ≤ a * b / 2 - (r - 1) / 6 - a * b / 4 := by linarith
  have ab := mul_pos a0 b0
  have l2 := mul_le_mul_of_nonneg_left l (show 0 ≤ 4 * (3 * a + 4 * b) by linarith)
  have l3 : 8 * b + a * b - 12 ≤ 1.7872 * b ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b1)]
  have l4 := mul_le_mul_of_nonneg_left l3 a0.le
  have l5 := mul_nonneg ab.le a0.le
  linarith

theorem good_large {a b r : ℝ} (rl : 1.4142 < r) (ru : r < 1.4143) (a0 : 0 < a) (b0 : 0 < b) (sq : a ^ 2 + b ^ 2 ≤ 2.789) (hf : 2 * (a * b) ≤ a + b)
    (M0 : 0.5 ≤ a * b) (M1 : a * b ≤ 1.1) : Good a b (a * b / 2 - (r - 1) / 6) := by
  have sq' : b ^ 2 + a ^ 2 ≤ 2.789 := by linarith
  have M0' : 0.5 ≤ b * a := by linarith
  have M1' : b * a ≤ 1.1 := by linarith
  have x2 := ex_large rl ru b0 a0 sq' M0' M1'
  have t1 := two_of a0 b0 (by linarith) (by linarith)
  have t2 := two_of b0 a0 (by linarith) (by linarith)
  have g : a * b / 4 ≤ a * b / 2 - (r - 1) / 6 := by linarith
  have q : a * b ≤ 2 := by linarith
  refine ⟨a0, b0, q, hf, t1, t2, g, ex_large rl ru a0 b0 sq M0 M1, ?_⟩
  rw [mul_comm b a] at x2 ⊢; exact x2

set_option maxHeartbeats 400000 in
/-- **Theorem 14.** One tilted and k² upright squares: total at most k + (2/3)(√2 - 1)/k. -/
theorem one_tilted_best {k : ℕ} (hk : 0 < k) (H : OneTilted x y d x₀ y₀ p c s) (hc : Fintype.card ι = k ^ 2) :
    p + ∑ i, d i ≤ k + 2 / 3 * (Real.sqrt 2 - 1) / k := by
  have K : (0:ℝ) < k := by exact_mod_cast hk
  have r0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have r2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  generalize Real.sqrt 2 = r at *
  have rl : 1.4142 < r := by nlinarith
  have ru : r < 1.4143 := by nlinarith
  have un := H.unit
  have L0 : 0 < k * p := mul_pos K H.hp
  -- notation: E = excess in units of 1/k, L = k p, m = c s, u = c + s
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, d i := ⟨_, rfl⟩
  suffices key : k * p + k * S - k ^ 2 ≤ 2 / 3 * (r - 1) by
    rw [← hS]
    have e : (k:ℝ) + 2 / 3 * (r - 1) / k = (k * k + 2 / 3 * (r - 1)) / k := by field_simp
    rw [e, le_div_iff₀ K]; linarith
  have u0 : 0 < c + s := add_pos H.hc H.hs
  have m0 : 0 < c * s := mul_pos H.hc H.hs
  have um : (c + s) ^ 2 = 1 + 2 * (c * s) := by linarith
  have ur : c + s ≤ r := by by_contra q; rw [not_le] at q; nlinarith [sq_nonneg (c - s)]
  have u1 : 1 < c + s := by nlinarith
  -- first bound
  have B1 : (k * p) + (k * S - k ^ 2) * (c + s) ≤ 0 := by
    have a := H.inner hk hc
    rw [← hS] at a
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a u0.le) K.le
    have e : (p / (c + s) + S) * (c + s) = p + S * (c + s) := by field_simp
    rw [e] at this; linarith
  have B0 := H.area_bound hk hc
  rw [← hS] at B0
  have B0' : 2 * (k * S) ≤ 2 * k ^ 2 - (k * p) ^ 2 := by have := mul_le_mul_of_nonneg_left B0 K.le; linarith
  obtain ⟨E, hE⟩ : ∃ E, E = k * p + k * S - k ^ 2 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = 2 / 3 * (r - 1) := ⟨_, rfl⟩
  rw [← hE, ← he]
  by_contra con; rw [not_le] at con
  have e1 : 0.2761 < e := by rw [he]; linarith
  have e2 : e < 0.2763 := by rw [he]; linarith
  obtain ⟨T, hT⟩ : ∃ T, T = k * p - e := ⟨_, rfl⟩
  have B1' : k * p < T * (c + s) := by
    have : k * p ≤ (k * p - E) * (c + s) := by
      have : k * S - k ^ 2 = E - k * p := by rw [hE]; ring
      rw [this] at B1; linarith
    have := mul_lt_mul_of_pos_right con u0
    rw [hT]; linarith
  have T0 : 0 < T := by by_contra q; rw [not_lt] at q; have := mul_nonneg (neg_nonneg.2 q) u0.le; linarith
  have T1 : 2 / 3 < T := by
    have := mul_le_mul_of_nonneg_left ur T0.le
    have h : e < T * (r - 1) := by linarith
    rw [he] at h
    exact lt_of_mul_lt_mul_right h (by linarith)
  rcases le_total ((k * p) ^ 2) 2 with h2 | h2
  · -- up to p = √2/k
    have a := small hk H hc h2
    rw [← hS] at a
    have a1 : (k * p) ^ 2 * (3 + 2 * (c * s) - 1) < 4 * T := by
      have : 2 * E = 2 * (k * p) + 2 * (k * S) - 2 * k ^ 2 := by rw [hE]; ring
      rw [hT]; linarith
    -- square the first bound
    have a2 : (k * p) ^ 2 < T ^ 2 * (1 + 2 * (c * s)) := by
      have := pow_lt_pow_left₀ B1' L0.le two_ne_zero
      rw [mul_pow T, um] at this; exact this
    have a3 : (k * p) ^ 2 * (T ^ 2 + (k * p) ^ 2) < 4 * T ^ 3 := by
      have t2 : 0 < T ^ 2 := by positivity
      have l2 : 0 < (k * p) ^ 2 := by positivity
      have := mul_lt_mul_of_pos_left a1 t2
      have := mul_lt_mul_of_pos_left a2 l2
      linarith
    have a4 : k * p = T + e := by rw [hT]; ring
    rw [a4] at a3
    obtain ⟨z, hz⟩ : ∃ z, z = 3 / 2 * T - 1 := ⟨_, rfl⟩
    have z0 : 0 < z := by rw [hz]; linarith
    have T2 : T = 2 / 3 * (1 + z) := by rw [hz]; ring
    have hr : r = 1.4142 + (r - 1.4142) := by ring
    have fin : 0 ≤ ((1 + z) + (r - 1)) ^ 2 * ((1 + z) ^ 2 + ((1 + z) + (r - 1)) ^ 2) - 6 * (1 + z) ^ 3 := by
      have ident : ((1 + z) + (r - 1)) ^ 2 * ((1 + z) ^ 2 + ((1 + z) + (r - 1)) ^ 2) - 6 * (1 + z) ^ 3
          = (z + r) ^ 2 * ((1 + z) ^ 2 + (z + r) ^ 2) - 6 * (1 + z) ^ 3 := by ring
      have sq : (z + r) ^ 2 = z ^ 2 + 2 * r * z + 2 := by linear_combination r2
      rw [ident, sq]
      have z2 := mul_pos z0 z0
      have z3 := mul_pos z2 z0
      have f1 := mul_pos z0 (show 0 < 10 * r - 14 by linarith)
      have f2 : 0 < z ^ 2 * (4 * r - 3) := mul_pos (by positivity) (by linarith)
      have f3 : 0 < z ^ 3 * (6 * r - 4) := mul_pos (by positivity) (by linarith)
      have f4 : 0 < z ^ 4 := by positivity
      have : (z ^ 2 + 2 * r * z + 2) * ((1 + z) ^ 2 + (z ^ 2 + 2 * r * z + 2)) - 6 * (1 + z) ^ 3
          = z * (10 * r - 14) + z ^ 2 * (4 * r - 3) + z ^ 3 * (6 * r - 4) + 2 * z ^ 4 := by linear_combination (4 * z ^ 2) * r2
      rw [this]; linarith
    rw [T2, he] at a3
    linarith
  · -- larger P
    have rL : r ≤ k * p := by by_contra q; rw [not_le] at q; nlinarith
    have LU : k * p < 1.67 := by
      by_contra q; rw [not_lt] at q
      have : 2 * E ≤ 2 * (k * p) - (k * p) ^ 2 := by rw [hE]; linarith
      nlinarith
    rcases le_total (T) (1 + c * s) with h3 | h3
    · -- replace P by a square of side √2/k
      have q0 : 0 < r / k := div_pos r0 K
      have q1 : r / k ≤ p := by rw [div_le_iff₀ K]; linarith
      have kr : k * (r / k) = r := by field_simp
      have a := small hk (H.shrink q0 q1) hc (by rw [kr]; nlinarith)
      rw [← hS, kr] at a
      have : E ≤ k * p - (1 + c * s) := by rw [hE]; nlinarith
      linarith
    · have TU : T < 1.394 := by rw [hT]; linarith
      have m1 : c * s ≤ 0.394 := by linarith
      have Lsq : (k * p) ^ 2 ≤ 2.789 := by nlinarith
      have M1 : (k * p) ^ 2 * (c * s) ≤ 1.1 := by
        have := mul_le_mul Lsq m1 m0.le (by norm_num); linarith
      have M0 : 0.5 ≤ (k * p) ^ 2 * (c * s) := by
        have a2 : (k * p) ^ 2 < T ^ 2 * (1 + 2 * (c * s)) := by
          have := pow_lt_pow_left₀ B1' L0.le two_ne_zero
          rw [mul_pow T, um] at this; exact this
        have a4 : k * p = T + e := by rw [hT]; ring
        have a5 : 2 * T * e + e ^ 2 < 2 * T ^ 2 * (c * s) := by rw [a4] at a2; linarith
        have a6 : 1.198 * T ≤ k * p := by rw [a4]; linarith
        have a7 : (1.198 * T) ^ 2 ≤ (k * p) ^ 2 := pow_le_pow_left₀ (by linarith) a6 2
        have a8 := mul_le_mul_of_nonneg_right a7 m0.le
        have T3 : 1.1379 ≤ T := by rw [hT]; linarith
        have a9 : 0.7045 ≤ 2 * T * e + e ^ 2 := by
          have w1 := mul_le_mul T3 e1.le (by norm_num) T0.le
          have w2 := mul_le_mul e1.le e1.le (by norm_num) (by linarith : (0:ℝ) ≤ e)
          linarith only [w1, w2]
        linarith only [a5, a8, a9]
      have hf : 2 * (k * p) * (c * s) ≤ c + s := half_large L0 LU u1 um m1
      have G : Good (k * p * s) (k * p * c) ((k * p * s) * (k * p * c) / 2 - (r - 1) / 6) := by
        have ab : (k * p * s) * (k * p * c) = (k * p) ^ 2 * (c * s) := by ring
        have sq : (k * p * s) ^ 2 + (k * p * c) ^ 2 ≤ 2.789 := by
          have : (k * p * s) ^ 2 + (k * p * c) ^ 2 = (k * p) ^ 2 * (c ^ 2 + s ^ 2) := by ring
          rw [this, un, mul_one]; exact Lsq
        have hf' : 2 * ((k * p * s) * (k * p * c)) ≤ k * p * s + k * p * c := by
          have := mul_le_mul_of_nonneg_left hf L0.le; linarith
        rw [← ab] at M0 M1
        exact good_large rl ru (mul_pos L0 H.hs) (mul_pos L0 H.hc) sq hf' M0 M1
      have a := from_gains hk H hc G
      rw [← hS] at a
      have e3 : (k * p * (c + s)) ^ 2 = (k * p) ^ 2 + 2 * ((k * p * s) * (k * p * c)) := by
        rw [mul_pow, um]; ring
      rw [e3] at a
      have : 2 * E ≤ 2 * (k * p) - (k * p) ^ 2 - 2 / 3 * (r - 1) := by rw [hE]; linarith
      have : 2 * (k * p) - (k * p) ^ 2 ≤ 2 * r - 2 := by nlinarith
      rw [he] at con; linarith

#print axioms one_tilted_best
end F10
