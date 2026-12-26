/- The mean length of the chords that vertical lines cut out of P, and Theorem 5. No measure theory is used. -/
import F10.Squares
namespace F10
open Finset
variable {ι : Type}

/-- positive part -/
noncomputable def g (z : ℝ) : ℝ := max z 0

theorem g_pos {z : ℝ} (h : 0 ≤ z) : g z = z := max_eq_left h
theorem g_neg {z : ℝ} (h : z ≤ 0) : g z = 0 := max_eq_right h
theorem g_nonneg (z : ℝ) : 0 ≤ g z := le_max_right _ _

theorem g_step {z h : ℝ} (hh : 0 ≤ h) : h * g z ≤ g (z + h) ^ 2 / 2 - g z ^ 2 / 2 ∧ g (z + h) ^ 2 / 2 - g z ^ 2 / 2 ≤ h * g z + h ^ 2 / 2 := by
  have hh2 := mul_nonneg hh hh
  rcases le_total 0 z with a | a
  · rw [g_pos a, g_pos (by linarith)]; constructor <;> nlinarith
  · rw [g_neg a]
    rcases le_total 0 (z + h) with b | b
    · rw [g_pos b]
      have := mul_nonneg b b
      have : (z + h) * (z + h) ≤ h * h := mul_self_le_mul_self b (by linarith)
      constructor <;> nlinarith
    · rw [g_neg b]; constructor <;> nlinarith

/-- length of the chord of P on the vertical line at distance a from the left side of the box -/
noncomputable def chord (p c s a : ℝ) : ℝ := (c / s + s / c) * (g a - g (a - p * s) - g (a - p * c) + g (a - p * (c + s)))

/-- area of the part of P to the left of this line -/
noncomputable def area (p c s a : ℝ) : ℝ := (c / s + s / c) * (g a ^ 2 / 2 - g (a - p * s) ^ 2 / 2 - g (a - p * c) ^ 2 / 2 + g (a - p * (c + s)) ^ 2 / 2)

theorem chord_step {p c s : ℝ} (c0 : 0 < c) (s0 : 0 < s) (a : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    area p c s (a + h) - area p c s a - (c / s + s / c) * h ^ 2 ≤ h * chord p c s a := by
  have K : 0 < c / s + s / c := by positivity
  have h1 := (g_step (z := a) hh).2
  have h2 := (g_step (z := a - p * s) hh).1
  have h3 := (g_step (z := a - p * c) hh).1
  have h4 := (g_step (z := a - p * (c + s)) hh).2
  rw [show a - p * s + h = a + h - p * s by ring] at h2
  rw [show a - p * c + h = a + h - p * c by ring] at h3
  rw [show a - p * (c + s) + h = a + h - p * (c + s) by ring] at h4
  have := mul_le_mul_of_nonneg_left (show
    (g (a + h) ^ 2 / 2 - g (a + h - p * s) ^ 2 / 2 - g (a + h - p * c) ^ 2 / 2 + g (a + h - p * (c + s)) ^ 2 / 2)
    - (g a ^ 2 / 2 - g (a - p * s) ^ 2 / 2 - g (a - p * c) ^ 2 / 2 + g (a - p * (c + s)) ^ 2 / 2) - h ^ 2
    ≤ h * (g a - g (a - p * s) - g (a - p * c) + g (a - p * (c + s))) by linarith) K.le
  unfold area chord; linarith

theorem chord_sum {p c s : ℝ} (hp : 0 < p) (c0 : 0 < c) (s0 : 0 < s) (h1 : c ^ 2 + s ^ 2 = 1) {X : ℝ} (X0 : 0 ≤ X) (X1 : X + p * (c + s) ≤ 1)
    {Q : ℕ} (hQ : 0 < Q) : Q * p ^ 2 - (c / s + s / c) ≤ ∑ q ∈ range Q, chord p c s ((q:ℝ) / Q - X) := by
  have Q0 : (0:ℝ) < Q := by exact_mod_cast hQ
  have pc := mul_pos hp c0
  have ps := mul_pos hp s0
  have step : ∀ m : ℕ, area p c s ((m:ℝ) / Q - X) - area p c s (0 - X) - m * ((c / s + s / c) * (1 / Q) ^ 2) ≤ (1 / Q) * ∑ q ∈ range m, chord p c s ((q:ℝ) / Q - X) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, mul_add]
      have := chord_step (p := p) c0 s0 ((m:ℝ) / Q - X) (h := 1 / Q) (by positivity)
      rw [show (m:ℝ) / Q - X + 1 / Q = ((m + 1 : ℕ) : ℝ) / Q - X by push_cast; ring] at this
      push_cast at this ⊢; linarith
  have f := step Q
  rw [div_self Q0.ne'] at f
  have e0 : area p c s (0 - X) = 0 := by
    unfold area; rw [g_neg (by linarith), g_neg (by linarith), g_neg (by linarith), g_neg (by linarith)]; ring
  have e1 : area p c s (1 - X) = p ^ 2 := by
    unfold area; rw [g_pos (by linarith), g_pos (by linarith), g_pos (by linarith), g_pos (by linarith)]
    have : (c / s + s / c) = 1 / (s * c) := by field_simp; linarith
    rw [this]; field_simp; ring
  rw [e0, e1] at f
  have := mul_le_mul_of_nonneg_left f Q0.le
  have e2 : (Q:ℝ) * (p ^ 2 - 0 - Q * ((c / s + s / c) * (1 / Q) ^ 2)) = Q * p ^ 2 - (c / s + s / c) := by field_simp; ring
  have e3 : ∀ S : ℝ, (Q:ℝ) * (1 / Q * S) = S := by intro S; field_simp
  rw [e2, e3] at this; exact this

variable [Fintype ι] {x y d : ι → ℝ} {x₀ y₀ p c s : ℝ}

/-- the upright squares leave room for the chord of P on every vertical line -/
theorem OneTilted.chord_load (H : OneTilted x y d x₀ y₀ p c s) (t : ℝ) :
    ∑ i ∈ on (fun i => x i - d i / 2) d t, d i ≤ 1 - chord p c s (t - (x₀ - p * (c + s) / 2)) := by
  have U := H.uprights
  have c0 := H.hc; have s0 := H.hs
  have ps := mul_pos H.hp s0
  have pc := mul_pos H.hp c0
  obtain ⟨_, _, b0, b1⟩ := bounds H.hp H.unit c0.le s0.le H.insideP
  have triv : ∑ i ∈ on (fun i => x i - d i / 2) d t, d i ≤ 1 := by
    have := disj_sum (on (fun i => x i - d i / 2) d t) (fun i => y i - d i / 2) d (fun i _ => U.pos i) 0 1 zero_le_one (fun i _ => ⟨U.y0 i, U.y1 i⟩) U.ysep
    linarith
  obtain ⟨a, ha⟩ : ∃ a, a = t - (x₀ - p * (c + s) / 2) := ⟨_, rfl⟩
  rw [← ha]
  rcases le_total a 0 with h0 | h0
  · have : chord p c s a = 0 := by unfold chord; rw [g_neg h0, g_neg (by linarith), g_neg (by linarith), g_neg (by linarith)]; ring
    rw [this]; linarith
  rcases le_or_gt (p * (c + s)) a with h1 | h1
  · have : chord p c s a = 0 := by unfold chord; rw [g_pos h0, g_pos (by linarith), g_pos (by linarith), g_pos (by linarith)]; ring
    rw [this]; linarith
  obtain ⟨A, hA⟩ : ∃ A, A = c / s := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = s / c := ⟨_, rfl⟩
  have As : A * s = c := by rw [hA]; field_simp
  have Bc : B * c = s := by rw [hB]; field_simp
  have A0 : 0 < A := by rw [hA]; positivity
  have B0 : 0 < B := by rw [hB]; positivity
  have pAs : p * (A * s) = p * c := by rw [As]
  have pBc : p * (B * c) = p * s := by rw [Bc]
  -- the chord is [y' + lo, y' + hi]
  have hgap := disj_sum_gap (on (fun i => x i - d i / 2) d t) (fun i => y i - d i / 2) d (fun i _ => U.pos i)
    (lo := y₀ - p * (c + s) / 2 + max ((p * s - a) * A) ((a - p * s) * B)) (hi := y₀ - p * (c + s) / 2 + min (p * c + a * B) (p * s + (p * (c + s) - a) * A))
    (by
      have : 0 ≤ max ((p * s - a) * A) ((a - p * s) * B) := by
        rcases le_total a (p * s) with h | h
        · exact le_max_of_le_left (mul_nonneg (by linarith) A0.le)
        · exact le_max_of_le_right (mul_nonneg (by linarith) B0.le)
      linarith)
    (by
      have : min (p * c + a * B) (p * s + (p * (c + s) - a) * A) ≤ p * (c + s) := by
        rcases le_total a (p * c) with h | h
        · refine min_le_of_left_le ?_; have := mul_le_mul_of_nonneg_right h B0.le; linarith
        · refine min_le_of_right_le ?_; have := mul_le_mul_of_nonneg_right h A0.le; linarith
      linarith)
    (fun i _ => ⟨U.y0 i, U.y1 i⟩) U.ysep (fun i hi => ?_)
  · have : chord p c s a ≤ min (p * c + a * B) (p * s + (p * (c + s) - a) * A) - max ((p * s - a) * A) ((a - p * s) * B) := by
      unfold chord; rw [← hA, ← hB, g_pos h0, g_neg (z := a - p * (c + s)) (by linarith)]
      have w1 := mul_nonneg h0 A0.le
      have w2 := mul_nonneg h0 B0.le
      rw [le_sub_iff_add_le, le_min_iff]
      rcases le_total a (p * s) with h | h <;> rcases le_total a (p * c) with h' | h'
      all_goals
        have v1 := mul_nonneg (sub_nonneg.2 h) A0.le
        have v2 := mul_nonneg (sub_nonneg.2 h) B0.le
        have v3 := mul_nonneg (sub_nonneg.2 h') A0.le
        have v4 := mul_nonneg (sub_nonneg.2 h') B0.le
      · rw [g_neg (by linarith), g_neg (by linarith), max_eq_left (by linarith)]; constructor <;> linarith
      · rw [g_neg (by linarith), g_pos (z := a - p * c) (by linarith), max_eq_left (by linarith)]; constructor <;> linarith
      · rw [g_pos (z := a - p * s) (by linarith), g_neg (by linarith), max_eq_right (by linarith)]; constructor <;> linarith
      · rw [g_pos (z := a - p * s) (by linarith), g_pos (z := a - p * c) (by linarith), max_eq_right (by linarith)]; constructor <;> linarith
    linarith
  · rw [mem_on] at hi
    have hi1 := hi.1; have hi2 := hi.2
    beta_reduce at hi1 hi2 ⊢
    rcases H.enters i with (h | h | h | h) | ⟨fx, fy, h⟩
    · linarith
    · linarith
    · left
      have : 0 ≤ max ((p * s - a) * A) ((a - p * s) * B) := by
        rcases le_total a (p * s) with h | h
        · exact le_max_of_le_left (mul_nonneg (by linarith) A0.le)
        · exact le_max_of_le_right (mul_nonneg (by linarith) B0.le)
      linarith
    · right
      have : min (p * c + a * B) (p * s + (p * (c + s) - a) * A) ≤ p * (c + s) := by
        rcases le_total a (p * c) with h | h
        · refine min_le_of_left_le ?_; have := mul_le_mul_of_nonneg_right h B0.le; linarith
        · refine min_le_of_right_le ?_; have := mul_le_mul_of_nonneg_right h A0.le; linarith
      linarith
    · cases fx <;> cases fy <;> simp only [At, depth, Bool.xor_self, Bool.false_xor, Bool.xor_false, Bool.false_eq_true, ite_false, ite_true] at h
      · left
        have e := le_max_left ((p * s - a) * A) ((a - p * s) * B)
        have : (y i - d i / 2 + d i - (y₀ - p * (c + s) / 2)) * s ≤ ((p * s - a) * A) * s := by
          have r := mul_le_mul_of_nonneg_right (show a ≤ x i - d i / 2 + d i - (x₀ - p * (c + s) / 2) by linarith) c0.le
          have : ((p * s - a) * A) * s = (p * s - a) * c := by rw [mul_assoc, As]
          linarith
        have := le_of_mul_le_mul_right this s0
        linarith
      · right
        have e := min_le_left (p * c + a * B) (p * s + (p * (c + s) - a) * A)
        have : (p * c + a * B) * c ≤ (y i - d i / 2 - (y₀ - p * (c + s) / 2)) * c := by
          have r := mul_le_mul_of_nonneg_right (show a ≤ x i - d i / 2 + d i - (x₀ - p * (c + s) / 2) by linarith) s0.le
          have : a * B * c = a * s := by rw [mul_assoc, Bc]
          linarith
        have := le_of_mul_le_mul_right this c0
        linarith
      · left
        have e := le_max_right ((p * s - a) * A) ((a - p * s) * B)
        have : (y i - d i / 2 + d i - (y₀ - p * (c + s) / 2)) * c ≤ ((a - p * s) * B) * c := by
          have r := mul_le_mul_of_nonneg_right (show p * (c + s) - a ≤ x₀ - p * (c + s) / 2 + p * (c + s) - (x i - d i / 2) by linarith) s0.le
          have : ((a - p * s) * B) * c = (a - p * s) * s := by rw [mul_assoc, Bc]
          linarith
        have := le_of_mul_le_mul_right this c0
        linarith
      · right
        have e := min_le_right (p * c + a * B) (p * s + (p * (c + s) - a) * A)
        have : (p * s + (p * (c + s) - a) * A) * s ≤ (y i - d i / 2 - (y₀ - p * (c + s) / 2)) * s := by
          have r := mul_le_mul_of_nonneg_right (show p * (c + s) - a ≤ x₀ - p * (c + s) / 2 + p * (c + s) - (x i - d i / 2) by linarith) c0.le
          have : (p * (c + s) - a) * A * s = (p * (c + s) - a) * c := by rw [mul_assoc, As]
          linarith
        have := le_of_mul_le_mul_right this s0
        linarith

/-- inequality (1) with the chords of P -/
theorem OneTilted.ineq_chord {k : ℕ} (hk : 0 < k) (H : OneTilted x y d x₀ y₀ p c s) {a : ℝ} (a0 : 0 ≤ a) (a1 : a < 1 / k) :
    ∑ i, d i ≤ k - ∑ j ∈ range k, chord p c s (a + (j:ℝ) / k - (x₀ - p * (c + s) / 2)) - (∑ i, hits k (x i - d i / 2) (d i) a - Fintype.card ι) / k := by
  have U := H.uprights
  have s1 : ∑ i, d i ≤ ∑ i, (hits k (x i - d i / 2) (d i) a * d i - (hits k (x i - d i / 2) (d i) a - 1) / k) := sum_le_sum fun i _ => slack hk (U.x0 i) (U.x1 i) a0 a1
  have s2 : ∑ i, hits k (x i - d i / 2) (d i) a * d i ≤ k - ∑ j ∈ range k, chord p c s (a + (j:ℝ) / k - (x₀ - p * (c + s) / 2)) := by
    have : ∑ i, hits k (x i - d i / 2) (d i) a * d i = ∑ j ∈ range k, ∑ i, hit (x i - d i / 2) (d i) (a + (j:ℝ) / k) * d i := by
      rw [sum_comm]; refine sum_congr rfl fun i _ => ?_; unfold hits; rw [sum_mul]
    rw [this]
    have := sum_le_sum (s := range k) fun j _ => (load_on (fun i => x i - d i / 2) d (a + (j:ℝ) / k)).le.trans (H.chord_load (a + (j:ℝ) / k))
    rw [sum_sub_distrib] at this
    simpa using this
  have s3 : ∑ i, (hits k (x i - d i / 2) (d i) a - 1) / (k:ℝ) = (∑ i, (hits k (x i - d i / 2) (d i) a - 1)) / k := by simp only [div_eq_mul_inv, sum_mul]
  rw [sum_sub_distrib, s3, sum_sub_distrib] at s1
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at s1
  linarith

/-- the bound that the areas give -/
theorem OneTilted.area_bound {k : ℕ} (hk : 0 < k) (H : OneTilted x y d x₀ y₀ p c s) (hc : Fintype.card ι = k ^ 2) : 2 * ∑ i, d i ≤ 2 * k - k * p ^ 2 := by
  have K : (0:ℝ) < k := by exact_mod_cast hk
  have U := H.uprights
  obtain ⟨b0, b1, _, _⟩ := bounds H.hp H.unit H.hc.le H.hs.le H.insideP
  by_contra h; rw [not_le] at h
  have hh : 0 < 2 * ∑ i, d i - (2 * k - k * p ^ 2) := by linarith
  have C0 : 0 < c / s + s / c := by have := H.hc; have := H.hs; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((c / s + s / c + k) / (2 * ∑ i, d i - (2 * k - k * p ^ 2)))
  have M : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have N0 : 0 < N := by exact_mod_cast M
  rw [div_lt_iff₀ hh] at hN
  have hc' : (Fintype.card ι : ℝ) = k ^ 2 := by exact_mod_cast hc
  -- sum over the offsets
  have e1 := sum_le_sum (s := range N) fun l hl => H.ineq_chord hk (a := (l:ℝ) / (k * N)) (by positivity) (by
        rw [div_lt_div_iff₀ (by positivity) K]
        have : (l:ℝ) < N := by exact_mod_cast mem_range.1 hl
        have := mul_lt_mul_of_pos_right this K; linarith)
  have e2 : k * N * p ^ 2 - (c / s + s / c) ≤ ∑ l ∈ range N, ∑ j ∈ range k, chord p c s ((l:ℝ) / (k * N) + (j:ℝ) / k - (x₀ - p * (c + s) / 2)) := by
    have := chord_sum H.hp H.hc H.hs H.unit b0 (by linarith) (Nat.mul_pos hk N0)
    rw [sum_blocks, sum_comm] at this
    push_cast at this
    refine this.trans (le_of_eq (sum_congr rfl fun l _ => sum_congr rfl fun j _ => ?_))
    congr 2; field_simp; ring
  have e3 : k * N * ∑ i, d i - Fintype.card ι ≤ ∑ l ∈ range N, ∑ i, hits k (x i - d i / 2) (d i) ((l:ℝ) / (k * N)) := by
    rw [sum_comm]
    have := sum_le_sum (s := univ) fun i (_ : i ∈ univ) => mean_hits hk N0 (U.x0 i) (U.x1 i)
    rw [sum_sub_distrib, ← mul_sum] at this
    simpa using this
  have e4 : ∑ l ∈ range N, (∑ i, hits k (x i - d i / 2) (d i) ((l:ℝ) / (k * N)) - Fintype.card ι) / (k:ℝ)
      = (∑ l ∈ range N, ∑ i, hits k (x i - d i / 2) (d i) ((l:ℝ) / (k * N)) - N * Fintype.card ι) / k := by
    simp only [div_eq_mul_inv]; rw [← sum_mul, sum_sub_distrib]; simp
  rw [sum_sub_distrib, sum_sub_distrib, e4] at e1
  simp only [sum_const, card_range, nsmul_eq_mul] at e1
  have e5 : (k * N * ∑ i, d i - k ^ 2 - N * k ^ 2) / k ≤ (∑ l ∈ range N, ∑ i, hits k (x i - d i / 2) (d i) ((l:ℝ) / (k * N)) - N * Fintype.card ι) / k := by
    refine div_le_div_of_nonneg_right ?_ K.le; rw [hc'] at e3 ⊢; linarith
  have e6 : (k * N * ∑ i, d i - k ^ 2 - N * k ^ 2) / k = N * ∑ i, d i - k - N * k := by field_simp
  rw [e6] at e5
  linarith

/-- P may be replaced by an upright square of side p / (c + s) -/
theorem OneTilted.inner {k : ℕ} (hk : 0 < k) (H : OneTilted x y d x₀ y₀ p c s) (hc : Fintype.card ι = k ^ 2) : p / (c + s) + ∑ i, d i ≤ k := by
  have U := H.uprights
  have u0 : 0 < c + s := add_pos H.hc H.hs
  obtain ⟨b0, b1, b2, b3⟩ := bounds H.hp H.unit H.hc.le H.hs.le H.insideP
  obtain ⟨q, hq⟩ : ∃ q, q = p / (c + s) := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; exact div_pos H.hp u0
  have e : q * (c + s) = p := by rw [hq]; field_simp
  rw [← hq]
  have sub : openSquare x₀ y₀ q 1 0 ⊆ openSquare x₀ y₀ p c s := by
    intro z hz
    obtain ⟨⟨z1, z2⟩, z3, z4⟩ := mem_upright.1 hz
    have c0 := H.hc; have s0 := H.hs
    have a1 := mul_lt_mul_of_pos_right z1 c0; have a2 := mul_lt_mul_of_pos_right z2 c0
    have a3 := mul_lt_mul_of_pos_right z3 s0; have a4 := mul_lt_mul_of_pos_right z4 s0
    have a5 := mul_lt_mul_of_pos_right z1 s0; have a6 := mul_lt_mul_of_pos_right z2 s0
    have a7 := mul_lt_mul_of_pos_right z3 c0; have a8 := mul_lt_mul_of_pos_right z4 c0
    unfold openSquare
    refine ⟨?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> linarith
  have bq := bounds q0 (show (1:ℝ) ^ 2 + 0 ^ 2 = 1 by norm_num) zero_le_one le_rfl (fun z hz => H.insideP z (sub hz))
  refine stand_in hk U hc (a := x₀ - q / 2) q0 (by linarith [bq.1]) (by linarith [bq.2.1]) (fun t t0 t1 => ?_)
  have := disj_sum_gap (on (fun i => x i - d i / 2) d t) (fun i => y i - d i / 2) d (fun i _ => U.pos i) (lo := y₀ - q / 2) (hi := y₀ + q / 2)
    (by linarith [bq.2.2.1]) (by linarith [bq.2.2.2]) (fun i _ => ⟨U.y0 i, U.y1 i⟩) U.ysep (fun i hi => ?_)
  · linarith
  · rw [mem_on] at hi
    have hi1 := hi.1; have hi2 := hi.2
    beta_reduce at hi1 hi2 ⊢
    rcases upright_sep (H.hd i) q0 ((H.disjP i).mono_right sub) with (h | h) | (h | h)
    · linarith
    · linarith
    · left; linarith
    · right; linarith

/-- **Theorem 5.** One tilted and k² upright squares: total at most k + (√2 - 1)/k. -/
theorem one_tilted_bound {k : ℕ} (hk : 0 < k) (H : OneTilted x y d x₀ y₀ p c s) (hc : Fintype.card ι = k ^ 2) :
    p + ∑ i, d i ≤ k + (Real.sqrt 2 - 1) / k := by
  have K : (0:ℝ) < k := by exact_mod_cast hk
  have r0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have r2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  generalize Real.sqrt 2 = r at *
  have r1 : 1 < r := by nlinarith
  have u0 : 0 < c + s := add_pos H.hc H.hs
  have ur : c + s ≤ r := by
    have := mul_self_nonneg (c - s); have := H.unit
    by_contra q; rw [not_le] at q; nlinarith
  have key : k * (p + ∑ i, d i) ≤ k * k + (r - 1) := by
    rcases le_total (k * p) r with h | h
    · have a := H.inner hk hc
      have b : p / r ≤ p / (c + s) := div_le_div_of_nonneg_left H.hp.le u0 ur
      have e : p / r = p * r / 2 := by rw [div_eq_div_iff r0.ne' two_ne_zero]; linear_combination (-p) * r2
      have f := mul_le_mul_of_nonneg_left (show p + ∑ i, d i ≤ k + p * (1 - r / 2) by linarith) K.le
      have g := mul_le_mul_of_nonneg_right h (show 0 ≤ 1 - r / 2 by nlinarith)
      linarith
    · have a := mul_le_mul_of_nonneg_left (H.area_bound hk hc) K.le
      have b := mul_nonneg (sub_nonneg.2 h) (show 0 ≤ k * p + r - 2 by linarith)
      nlinarith
  have e : (k:ℝ) + (r - 1) / k = (k * k + (r - 1)) / k := by field_simp
  rw [e, le_div_iff₀ K]; linarith

#print axioms one_tilted_bound
end F10
