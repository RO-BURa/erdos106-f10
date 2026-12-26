/- Several tilted squares among upright ones: the sections with a vertical line, and the area inequality with the free corners of one box. -/
import F10.Means
import F10.Main
namespace F10
open Finset

section one
variable {x₀ y₀ p c s : ℝ}

/-- lower and upper end of the section of P at distance a from the left side of the box, measured from the bottom of the box -/
noncomputable def low (p c s a : ℝ) : ℝ := max ((p * s - a) * (c / s)) ((a - p * s) * (s / c))
noncomputable def high (p c s a : ℝ) : ℝ := min (p * c + a * (s / c)) (p * s + (p * (c + s) - a) * (c / s))

theorem low_nonneg (c0 : 0 < c) (s0 : 0 < s) (a : ℝ) : 0 ≤ low p c s a := by
  unfold low
  rcases le_total a (p * s) with h | h
  · exact le_max_of_le_left (mul_nonneg (by linarith) (by positivity))
  · exact le_max_of_le_right (mul_nonneg (by linarith) (by positivity))

theorem ratios (c0 : 0 < c) (s0 : 0 < s) (p : ℝ) : p * s * (c / s) = p * c ∧ p * c * (s / c) = p * s := by
  constructor <;> field_simp

theorem high_le (c0 : 0 < c) (s0 : 0 < s) (a : ℝ) : high p c s a ≤ p * (c + s) := by
  unfold high
  obtain ⟨e1, e2⟩ := ratios c0 s0 p
  have A0 : 0 < c / s := by positivity
  have B0 : 0 < s / c := by positivity
  rcases le_total a (p * c) with h | h
  · refine min_le_of_left_le ?_; have := mul_le_mul_of_nonneg_right h B0.le; linarith
  · refine min_le_of_right_le ?_; have := mul_le_mul_of_nonneg_right h A0.le; linarith

theorem low_lt_high (hp : 0 < p) (c0 : 0 < c) (s0 : 0 < s) {a : ℝ} (a0 : 0 < a) (a1 : a < p * (c + s)) : low p c s a < high p c s a := by
  unfold low high
  obtain ⟨e1, e2⟩ := ratios c0 s0 p
  have A0 : 0 < c / s := by positivity
  have B0 : 0 < s / c := by positivity
  have pc := mul_pos hp c0; have ps := mul_pos hp s0
  have h1 := mul_pos a0 A0; have h2 := mul_pos a0 B0
  have h3 := mul_pos (sub_pos.2 a1) A0; have h4 := mul_pos (sub_pos.2 a1) B0
  have h5 := mul_pos pc A0; have h6 := mul_pos ps B0
  refine max_lt (lt_min ?_ ?_) (lt_min ?_ ?_) <;> linarith

theorem chord_le (hp : 0 < p) (c0 : 0 < c) (s0 : 0 < s) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ p * (c + s)) : chord p c s a ≤ high p c s a - low p c s a := by
  unfold chord low high
  obtain ⟨e1, e2⟩ := ratios c0 s0 p
  have A0 : 0 < c / s := by positivity
  have B0 : 0 < s / c := by positivity
  generalize c / s = A at *
  generalize s / c = B at *
  have pc := mul_pos hp c0; have ps := mul_pos hp s0
  rw [g_pos h0, g_neg (z := a - p * (c + s)) (by linarith)]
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

theorem chord_out (hp : 0 < p) (c0 : 0 < c) (s0 : 0 < s) {a : ℝ} (h : a ≤ 0 ∨ p * (c + s) ≤ a) : chord p c s a = 0 := by
  have pc := mul_pos hp c0; have ps := mul_pos hp s0
  unfold chord
  rcases h with h | h
  · rw [g_neg h, g_neg (by linarith), g_neg (by linarith), g_neg (by linarith)]; ring
  · rw [g_pos (z := a) (by linarith), g_pos (by linarith), g_pos (by linarith), g_pos (by linarith)]; ring

/-- the four strict inequalities of a point between low and high -/
theorem between (c0 : 0 < c) (s0 : 0 < s) {a z : ℝ} :
    (low p c s a < z ↔ (p * s - a) * c < z * s ∧ (a - p * s) * s < z * c) ∧
    (z < high p c s a ↔ z * c < p * c * c + a * s ∧ z * s < p * s * s + (p * (c + s) - a) * c) := by
  have q1 : ∀ v : ℝ, v * (c / s) = v * c / s := fun v => by ring
  have q2 : ∀ v : ℝ, v * (s / c) = v * s / c := fun v => by ring
  unfold low high
  rw [max_lt_iff, lt_min_iff, q1, q2, q1, q2, div_lt_iff₀ s0, div_lt_iff₀ c0, ← sub_lt_iff_lt_add', ← sub_lt_iff_lt_add', lt_div_iff₀ c0, lt_div_iff₀ s0]
  refine ⟨Iff.rfl, ?_⟩
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

theorem mem_P (h1 : c ^ 2 + s ^ 2 = 1) (c0 : 0 < c) (s0 : 0 < s) {t z : ℝ} (hl : low p c s (t - (x₀ - p * (c + s) / 2)) < z - (y₀ - p * (c + s) / 2))
    (hh : z - (y₀ - p * (c + s) / 2) < high p c s (t - (x₀ - p * (c + s) / 2))) : (t, z) ∈ openSquare x₀ y₀ p c s := by
  obtain ⟨a1, a2⟩ := (between c0 s0).1.1 hl
  obtain ⟨a3, a4⟩ := (between c0 s0).2.1 hh
  have e : p * (c * c + s * s) = p := by rw [show c * c + s * s = 1 by linarith, mul_one]
  refine ⟨?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> simp only <;> linarith

/-- the open corner triangles of the box -/
def Tri (e : Bool × Bool) (x₀ y₀ p c s : ℝ) : Set (ℝ × ℝ) :=
  {q | q ∈ box x₀ y₀ p c s ∧ match e with
    | (false, false) => (q.1 - x₀) * c + (q.2 - y₀) * s < -(p / 2)
    | (false, true) => (q.1 - x₀) * s - (q.2 - y₀) * c < -(p / 2)
    | (true, false) => p / 2 < (q.1 - x₀) * s - (q.2 - y₀) * c
    | (true, true) => p / 2 < (q.1 - x₀) * c + (q.2 - y₀) * s}


theorem box_mem {q : ℝ × ℝ} : q ∈ box x₀ y₀ p c s ↔ (x₀ - p * (c + s) / 2 < q.1 ∧ q.1 < x₀ + p * (c + s) / 2) ∧ (y₀ - p * (c + s) / 2 < q.2 ∧ q.2 < y₀ + p * (c + s) / 2) := mem_upright

theorem low_tri (hp : 0 < p) (h1 : c ^ 2 + s ^ 2 = 1) (c0 : 0 < c) (s0 : 0 < s) {t z : ℝ} (t0 : 0 < t - (x₀ - p * (c + s) / 2)) (t1 : t - (x₀ - p * (c + s) / 2) < p * (c + s))
    (z0 : 0 < z - (y₀ - p * (c + s) / 2)) (hl : z - (y₀ - p * (c + s) / 2) < low p c s (t - (x₀ - p * (c + s) / 2))) :
    (t, z) ∈ Tri (decide (p * s < t - (x₀ - p * (c + s) / 2)), false) x₀ y₀ p c s := by
  have hb := (hl.trans (low_lt_high hp c0 s0 t0 t1)).trans_le (high_le c0 s0 _)
  have e : p * (c * c + s * s) = p := by rw [show c * c + s * s = 1 by linarith, mul_one]
  refine ⟨box_mem.2 ⟨⟨by simp only; linarith, by simp only; linarith⟩, by simp only; linarith, by simp only; linarith⟩, ?_⟩
  unfold low at hl
  rw [lt_max_iff] at hl
  by_cases h : p * s < t - (x₀ - p * (c + s) / 2)
  · rw [decide_eq_true h]; simp only
    rcases hl with hl | hl
    · have := mul_neg_of_neg_of_pos (sub_neg.2 h) (show 0 < c / s by positivity); linarith
    · rw [show ∀ v : ℝ, v * (s / c) = v * s / c from fun v => by ring, lt_div_iff₀ c0] at hl; linarith
  · rw [decide_eq_false h]; simp only
    rcases hl with hl | hl
    · rw [show ∀ v : ℝ, v * (c / s) = v * c / s from fun v => by ring, lt_div_iff₀ s0] at hl; linarith
    · have := mul_nonneg (sub_nonneg.2 (not_lt.1 h)) (show 0 ≤ s / c by positivity); linarith

theorem high_tri (hp : 0 < p) (h1 : c ^ 2 + s ^ 2 = 1) (c0 : 0 < c) (s0 : 0 < s) {t z : ℝ} (t0 : 0 < t - (x₀ - p * (c + s) / 2)) (t1 : t - (x₀ - p * (c + s) / 2) < p * (c + s))
    (z1 : z - (y₀ - p * (c + s) / 2) < p * (c + s)) (hh : high p c s (t - (x₀ - p * (c + s) / 2)) < z - (y₀ - p * (c + s) / 2)) :
    (t, z) ∈ Tri (decide (p * c < t - (x₀ - p * (c + s) / 2)), true) x₀ y₀ p c s := by
  have hb := ((low_nonneg c0 s0 _).trans_lt (low_lt_high hp c0 s0 t0 t1)).trans hh
  have e : p * (c * c + s * s) = p := by rw [show c * c + s * s = 1 by linarith, mul_one]
  obtain ⟨e1, e2⟩ := ratios c0 s0 p
  refine ⟨box_mem.2 ⟨⟨by simp only; linarith, by simp only; linarith⟩, by simp only; linarith, by simp only; linarith⟩, ?_⟩
  unfold high at hh
  rw [min_lt_iff] at hh
  have q1 : ∀ v : ℝ, v * (c / s) = v * c / s := fun v => by ring
  have q2 : ∀ v : ℝ, v * (s / c) = v * s / c := fun v => by ring
  by_cases h : p * c < t - (x₀ - p * (c + s) / 2)
  · rw [decide_eq_true h]; simp only
    rcases hh with hh | hh
    · have := mul_pos (sub_pos.2 h) (show 0 < s / c by positivity); linarith
    · rw [← lt_sub_iff_add_lt', q1, div_lt_iff₀ s0] at hh; linarith
  · rw [decide_eq_false h]; simp only
    rcases hh with hh | hh
    · rw [← lt_sub_iff_add_lt', q2, div_lt_iff₀ c0] at hh; linarith
    · have := mul_nonneg (sub_nonneg.2 (not_lt.1 h)) (show 0 ≤ c / s by positivity); linarith

/-- the section of the corner triangle e as a function of t; X is the left side of the box -/
noncomputable def tri (e : Bool × Bool) (X p c s t : ℝ) : ℝ :=
  match e with
  | (false, false) => (c / s) * ((X + p * s - t) * hit X (p * s) t)
  | (false, true) => (s / c) * ((X + p * c - t) * hit X (p * c) t)
  | (true, false) => (s / c) * ((t - (X + p * s)) * hit (X + p * s) (p * c) t)
  | (true, true) => (c / s) * ((t - (X + p * c)) * hit (X + p * c) (p * s) t)

theorem mean_tri (e : Bool × Bool) {X : ℝ} (hp : 0 < p) (c0 : 0 < c) (s0 : 0 < s) (X0 : 0 ≤ X) (X1 : X + p * (c + s) ≤ 1) :
    Mean (tri e X p c s) (p ^ 2 * (c * s) / 2) := by
  have pc := mul_pos hp c0; have ps := mul_pos hp s0
  obtain ⟨a, b⟩ := e
  cases a <;> cases b
  · exact ((mean_dec X0 ps.le (by linarith)).smul (c / s)).congr (fun _ _ _ => rfl) (by field_simp)
  · exact ((mean_dec X0 pc.le (by linarith)).smul (s / c)).congr (fun _ _ _ => rfl) (by field_simp)
  · exact ((mean_inc (z := X + p * s) (L := p * c) (by linarith) pc.le (by linarith)).smul (s / c)).congr (fun _ _ _ => rfl) (by field_simp)
  · exact ((mean_inc (z := X + p * c) (L := p * s) (by linarith) ps.le (by linarith)).smul (c / s)).congr (fun _ _ _ => rfl) (by field_simp)

theorem hit_one {x d t : ℝ} (h : x ≤ t ∧ t < x + d) : hit x d t = 1 := by unfold hit; rw [ite_eq_left h]
theorem hit_zero {x d t : ℝ} (h : t < x ∨ x + d ≤ t) : hit x d t = 0 := by
  unfold hit; rw [ite_eq_right]; rintro ⟨a, b⟩; rcases h with h | h <;> linarith

/-- outside the box the triangles have no section -/
theorem tri_out (e : Bool × Bool) {X t : ℝ} (hp : 0 < p) (c0 : 0 < c) (s0 : 0 < s) (h : t < X ∨ X + p * (c + s) ≤ t) : tri e X p c s t = 0 := by
  have pc := mul_pos hp c0; have ps := mul_pos hp s0
  obtain ⟨a, b⟩ := e
  cases a <;> cases b <;> simp only [tri] <;> rw [hit_zero (by rcases h with h | h; exacts [.inl (by linarith), .inr (by linarith)])] <;> ring

/-- the free triangles on one line -/
theorem tri_sum (free : Bool × Bool → Prop) [DecidablePred free] {X t : ℝ} (hp : 0 < p) (c0 : 0 < c) (s0 : 0 < s) (t0 : 0 < t - X) (t1 : t - X < p * (c + s)) :
    ∑ e, (if free e then tri e X p c s t else 0) ≤
      (if free (decide (p * s < t - X), false) then low p c s (t - X) else 0) + (if free (decide (p * c < t - X), true) then p * (c + s) - high p c s (t - X) else 0) := by
  have pc := mul_pos hp c0; have ps := mul_pos hp s0
  obtain ⟨e1, e2⟩ := ratios c0 s0 p
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have L : (if free (true, false) then tri (true, false) X p c s t else 0) + (if free (false, false) then tri (false, false) X p c s t else 0) ≤
      (if free (decide (p * s < t - X), false) then low p c s (t - X) else 0) := by
    by_cases h : p * s < t - X
    · rw [decide_eq_true h]
      have z : tri (false, false) X p c s t = 0 := by simp only [tri]; rw [hit_zero (.inr (by linarith))]; ring
      have o : tri (true, false) X p c s t ≤ low p c s (t - X) := by
        simp only [tri]; rw [hit_one ⟨by linarith, by linarith⟩]
        refine le_trans (le_of_eq ?_) (le_max_right _ _); ring
      rw [z, ite_self, add_zero]; split_ifs; exacts [o, le_rfl]
    · rw [decide_eq_false h]
      have z : tri (true, false) X p c s t = 0 := by
        simp only [tri]
        rcases (not_lt.1 h).lt_or_eq with q | q
        · rw [hit_zero (.inl (by linarith))]; ring
        · rw [show t - (X + p * s) = 0 by linarith]; ring
      have o : tri (false, false) X p c s t ≤ low p c s (t - X) := by
        simp only [tri]
        refine le_trans ?_ (le_max_left _ _)
        have n := mul_nonneg (sub_nonneg.2 (not_lt.1 h)) (show 0 ≤ c / s by positivity)
        unfold hit; split_ifs <;> linarith
      rw [z, ite_self, zero_add]; split_ifs; exacts [o, le_rfl]
  have M : (if free (true, true) then tri (true, true) X p c s t else 0) + (if free (false, true) then tri (false, true) X p c s t else 0) ≤
      (if free (decide (p * c < t - X), true) then p * (c + s) - high p c s (t - X) else 0) := by
    by_cases h : p * c < t - X
    · rw [decide_eq_true h]
      have z : tri (false, true) X p c s t = 0 := by simp only [tri]; rw [hit_zero (.inr (by linarith))]; ring
      have o : tri (true, true) X p c s t ≤ p * (c + s) - high p c s (t - X) := by
        simp only [tri]; rw [hit_one ⟨by linarith, by linarith⟩]
        have := min_le_right (p * c + (t - X) * (s / c)) (p * s + (p * (c + s) - (t - X)) * (c / s))
        unfold high; linarith
      rw [z, ite_self, add_zero]; split_ifs; exacts [o, le_rfl]
    · rw [decide_eq_false h]
      have z : tri (true, true) X p c s t = 0 := by
        simp only [tri]
        rcases (not_lt.1 h).lt_or_eq with q | q
        · rw [hit_zero (.inl (by linarith))]; ring
        · rw [show t - (X + p * c) = 0 by linarith]; ring
      have o : tri (false, true) X p c s t ≤ p * (c + s) - high p c s (t - X) := by
        simp only [tri]
        have := min_le_left (p * c + (t - X) * (s / c)) (p * s + (p * (c + s) - (t - X)) * (c / s))
        have n := mul_nonneg (sub_nonneg.2 (not_lt.1 h)) (show 0 ≤ s / c by positivity)
        unfold high hit; split_ifs <;> linarith
      rw [z, ite_self, zero_add]; split_ifs; exacts [o, le_rfl]
  linarith

theorem tri_convex (e : Bool × Bool) : Convex ℝ (Tri e x₀ y₀ p c s) := by
  intro P hP Q hQ a b ha hb hab
  obtain ⟨P1, P2⟩ := hP; obtain ⟨Q1, Q2⟩ := hQ
  refine ⟨openSquare_convex _ _ _ _ _ P1 Q1 ha hb hab, ?_⟩
  have hb' : b = 1 - a := by linarith
  subst hb'
  have key : ∀ U V M : ℝ, U < M → V < M → a * U + (1 - a) * V < M := by
    intro U V M h1 h2
    rcases ha.lt_or_eq with g | g
    · have := mul_lt_mul_of_pos_left h1 g; have := mul_le_mul_of_nonneg_left h2.le hb; linarith
    · rw [← g]; linarith
  obtain ⟨u, v⟩ := e
  cases u <;> cases v <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at P2 Q2 ⊢
  · have := key _ _ _ P2 Q2; linarith
  · have := key _ _ _ P2 Q2; linarith
  · have := key _ _ _ (neg_lt_neg P2) (neg_lt_neg Q2); linarith
  · have := key _ _ _ (neg_lt_neg P2) (neg_lt_neg Q2); linarith

/-- a point of a segment with a given first or second coordinate -/
theorem seg {A B v : ℝ} (h1 : A < v) (h2 : v < B) : ∃ l, 0 < l ∧ l < 1 ∧ (1 - l) * A + l * B = v := by
  have h : 0 < B - A := by linarith
  refine ⟨(v - A) / (B - A), div_pos (by linarith) h, by rw [div_lt_one h]; linarith, ?_⟩
  field_simp; ring

set_option maxHeartbeats 2000000 in
/-- **Lemma 19.** An open convex set disjoint from P meets at most one corner triangle. -/
theorem one_triangle (hp : 0 < p) (c0 : 0 < c) (s0 : 0 < s) (h1 : c ^ 2 + s ^ 2 = 1) {S : Set (ℝ × ℝ)} (So : IsOpen S) (Sc : Convex ℝ S)
    (Sd : Disjoint S (openSquare x₀ y₀ p c s)) {e e' : Bool × Bool} {A B : ℝ × ℝ} (A1 : A ∈ S) (A2 : A ∈ Tri e x₀ y₀ p c s) (B1 : B ∈ S) (B2 : B ∈ Tri e' x₀ y₀ p c s) :
    e = e' := by
  have ee : p * (c * c + s * s) = p := by rw [show c * c + s * s = 1 by linarith, mul_one]
  have pc := mul_pos hp c0; have ps := mul_pos hp s0
  have cc := mul_pos pc c0; have ss := mul_pos ps s0; have cs := mul_pos pc s0
  have c1 : c < 1 := by nlinarith
  have s1 : s < 1 := by nlinarith
  have pt : ∀ {A B : ℝ × ℝ} (l : ℝ), 0 < l → l < 1 → A ∈ S → B ∈ S → ((1 - l) * A.1 + l * B.1, (1 - l) * A.2 + l * B.2) ∈ S := by
    intro A B l l0 l1 a b
    have := Sc a b (show 0 ≤ 1 - l by linarith) l0.le (by ring)
    have e : (1 - l) • A + l • B = ((1 - l) * A.1 + l * B.1, (1 - l) * A.2 + l * B.2) := by ext <;> simp
    rw [e] at this; exact this
  have no : ∀ q ∈ S, q ∈ openSquare x₀ y₀ p c s → False := fun q a b => Set.disjoint_left.1 Sd a b
  -- the four adjacent pairs
  have adj1 : ∀ {A B}, A ∈ S → B ∈ S → A ∈ Tri (false, false) x₀ y₀ p c s → B ∈ Tri (true, false) x₀ y₀ p c s → False := by
    rintro A B a b ⟨a1, a2⟩ ⟨b1, b2⟩
    rw [box_mem] at a1 b1; simp only at a2 b2
    obtain ⟨⟨a3, a4⟩, a5, a6⟩ := a1; obtain ⟨⟨b3, b4⟩, b5, b6⟩ := b1
    have u1 := mul_pos (sub_pos.2 a3) c0; have u2 := mul_pos (sub_pos.2 a5) s0
    have v1 := mul_pos (sub_pos.2 b5) c0; have v2 := mul_pos (sub_pos.2 b4) s0
    have ax : A.1 - (x₀ - p * (c + s) / 2) < p * s := lt_of_mul_lt_mul_right (show _ * c < _ * c by linarith) c0.le
    have ay : A.2 - (y₀ - p * (c + s) / 2) < p * c := lt_of_mul_lt_mul_right (show _ * s < _ * s by linarith) s0.le
    have bx : p * s < B.1 - (x₀ - p * (c + s) / 2) := lt_of_mul_lt_mul_right (show _ * s < _ * s by linarith) s0.le
    have by' : B.2 - (y₀ - p * (c + s) / 2) < p * s := lt_of_mul_lt_mul_right (show _ * c < _ * c by linarith) c0.le
    obtain ⟨l, l0, l1, hl⟩ := seg (v := x₀ - p * (c + s) / 2 + p * s) (show A.1 < _ by linarith) (show _ < B.1 by linarith)
    refine no _ (pt l l0 l1 a b) ?_
    rw [hl]
    have m0 : 0 < 1 - l := by linarith
    have y0 : 0 < (1 - l) * A.2 + l * B.2 - (y₀ - p * (c + s) / 2) := by have := mul_pos m0 (sub_pos.2 a5); have := mul_pos l0 (sub_pos.2 b5); linarith
    have y1 : (1 - l) * A.2 + l * B.2 - (y₀ - p * (c + s) / 2) < p := by
      have := mul_lt_mul_of_pos_left (show A.2 - (y₀ - p * (c + s) / 2) < p by nlinarith) m0
      have := mul_lt_mul_of_pos_left (show B.2 - (y₀ - p * (c + s) / 2) < p by nlinarith) l0; linarith
    generalize (1 - l) * A.2 + l * B.2 = y at *
    have z1 := mul_pos y0 s0; have z2 := mul_pos y0 c0
    have z3 := mul_lt_mul'' y1 s1 y0.le s0.le; have z4 := mul_lt_mul'' y1 c1 y0.le c0.le
    refine ⟨?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> simp only <;> linarith
  have adj2 : ∀ {A B}, A ∈ S → B ∈ S → A ∈ Tri (false, true) x₀ y₀ p c s → B ∈ Tri (true, true) x₀ y₀ p c s → False := by
    rintro A B a b ⟨a1, a2⟩ ⟨b1, b2⟩
    rw [box_mem] at a1 b1; simp only at a2 b2
    obtain ⟨⟨a3, a4⟩, a5, a6⟩ := a1; obtain ⟨⟨b3, b4⟩, b5, b6⟩ := b1
    have u1 := mul_pos (sub_pos.2 a3) s0; have u2 := mul_pos (sub_pos.2 a6) c0
    have v1 := mul_pos (sub_pos.2 b6) s0; have v2 := mul_pos (sub_pos.2 b4) c0
    have ax : A.1 - (x₀ - p * (c + s) / 2) < p * c := lt_of_mul_lt_mul_right (show _ * s < _ * s by linarith) s0.le
    have ay : (y₀ + p * (c + s) / 2) - A.2 < p * s := lt_of_mul_lt_mul_right (show _ * c < _ * c by linarith) c0.le
    have bx : p * c < B.1 - (x₀ - p * (c + s) / 2) := lt_of_mul_lt_mul_right (show _ * c < _ * c by linarith) c0.le
    have by' : (y₀ + p * (c + s) / 2) - B.2 < p * c := lt_of_mul_lt_mul_right (show _ * s < _ * s by linarith) s0.le
    obtain ⟨l, l0, l1, hl⟩ := seg (v := x₀ - p * (c + s) / 2 + p * c) (show A.1 < _ by linarith) (show _ < B.1 by linarith)
    refine no _ (pt l l0 l1 a b) ?_
    rw [hl]
    have m0 : 0 < 1 - l := by linarith
    have y0 : 0 < (y₀ + p * (c + s) / 2) - ((1 - l) * A.2 + l * B.2) := by have := mul_pos m0 (sub_pos.2 a6); have := mul_pos l0 (sub_pos.2 b6); linarith
    have y1 : (y₀ + p * (c + s) / 2) - ((1 - l) * A.2 + l * B.2) < p := by
      have := mul_lt_mul_of_pos_left (show (y₀ + p * (c + s) / 2) - A.2 < p by nlinarith) m0
      have := mul_lt_mul_of_pos_left (show (y₀ + p * (c + s) / 2) - B.2 < p by nlinarith) l0; linarith
    generalize (1 - l) * A.2 + l * B.2 = y at *
    have z1 := mul_pos y0 s0; have z2 := mul_pos y0 c0
    have z3 := mul_lt_mul'' y1 s1 y0.le s0.le; have z4 := mul_lt_mul'' y1 c1 y0.le c0.le
    refine ⟨?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> simp only <;> linarith
  have adj3 : ∀ {A B}, A ∈ S → B ∈ S → A ∈ Tri (false, false) x₀ y₀ p c s → B ∈ Tri (false, true) x₀ y₀ p c s → False := by
    rintro A B a b ⟨a1, a2⟩ ⟨b1, b2⟩
    rw [box_mem] at a1 b1; simp only at a2 b2
    obtain ⟨⟨a3, a4⟩, a5, a6⟩ := a1; obtain ⟨⟨b3, b4⟩, b5, b6⟩ := b1
    have u1 := mul_pos (sub_pos.2 a3) c0; have u2 := mul_pos (sub_pos.2 a5) s0
    have v1 := mul_pos (sub_pos.2 b3) s0; have v2 := mul_pos (sub_pos.2 b6) c0
    have ax : A.1 - (x₀ - p * (c + s) / 2) < p * s := lt_of_mul_lt_mul_right (show _ * c < _ * c by linarith) c0.le
    have ay : A.2 - (y₀ - p * (c + s) / 2) < p * c := lt_of_mul_lt_mul_right (show _ * s < _ * s by linarith) s0.le
    have bx : B.1 - (x₀ - p * (c + s) / 2) < p * c := lt_of_mul_lt_mul_right (show _ * s < _ * s by linarith) s0.le
    have by' : p * c < B.2 - (y₀ - p * (c + s) / 2) := lt_of_mul_lt_mul_right (show _ * c < _ * c by linarith) c0.le
    obtain ⟨l, l0, l1, hl⟩ := seg (v := y₀ - p * (c + s) / 2 + p * c) (show A.2 < _ by linarith) (show _ < B.2 by linarith)
    refine no _ (pt l l0 l1 a b) ?_
    rw [hl]
    have m0 : 0 < 1 - l := by linarith
    have y0 : 0 < (1 - l) * A.1 + l * B.1 - (x₀ - p * (c + s) / 2) := by have := mul_pos m0 (sub_pos.2 a3); have := mul_pos l0 (sub_pos.2 b3); linarith
    have y1 : (1 - l) * A.1 + l * B.1 - (x₀ - p * (c + s) / 2) < p := by
      have := mul_lt_mul_of_pos_left (show A.1 - (x₀ - p * (c + s) / 2) < p by nlinarith) m0
      have := mul_lt_mul_of_pos_left (show B.1 - (x₀ - p * (c + s) / 2) < p by nlinarith) l0; linarith
    generalize (1 - l) * A.1 + l * B.1 = y at *
    have z1 := mul_pos y0 s0; have z2 := mul_pos y0 c0
    have z3 := mul_lt_mul'' y1 s1 y0.le s0.le; have z4 := mul_lt_mul'' y1 c1 y0.le c0.le
    refine ⟨?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> simp only <;> linarith
  have adj4 : ∀ {A B}, A ∈ S → B ∈ S → A ∈ Tri (true, false) x₀ y₀ p c s → B ∈ Tri (true, true) x₀ y₀ p c s → False := by
    rintro A B a b ⟨a1, a2⟩ ⟨b1, b2⟩
    rw [box_mem] at a1 b1; simp only at a2 b2
    obtain ⟨⟨a3, a4⟩, a5, a6⟩ := a1; obtain ⟨⟨b3, b4⟩, b5, b6⟩ := b1
    have u1 := mul_pos (sub_pos.2 a4) s0; have u2 := mul_pos (sub_pos.2 a5) c0
    have v1 := mul_pos (sub_pos.2 b4) c0; have v2 := mul_pos (sub_pos.2 b6) s0
    have ax : (x₀ + p * (c + s) / 2) - A.1 < p * c := lt_of_mul_lt_mul_right (show _ * s < _ * s by linarith) s0.le
    have ay : A.2 - (y₀ - p * (c + s) / 2) < p * s := lt_of_mul_lt_mul_right (show _ * c < _ * c by linarith) c0.le
    have bx : (x₀ + p * (c + s) / 2) - B.1 < p * s := lt_of_mul_lt_mul_right (show _ * c < _ * c by linarith) c0.le
    have by' : p * s < B.2 - (y₀ - p * (c + s) / 2) := lt_of_mul_lt_mul_right (show _ * s < _ * s by linarith) s0.le
    obtain ⟨l, l0, l1, hl⟩ := seg (v := y₀ - p * (c + s) / 2 + p * s) (show A.2 < _ by linarith) (show _ < B.2 by linarith)
    refine no _ (pt l l0 l1 a b) ?_
    rw [hl]
    have m0 : 0 < 1 - l := by linarith
    have y0 : 0 < (x₀ + p * (c + s) / 2) - ((1 - l) * A.1 + l * B.1) := by have := mul_pos m0 (sub_pos.2 a4); have := mul_pos l0 (sub_pos.2 b4); linarith
    have y1 : (x₀ + p * (c + s) / 2) - ((1 - l) * A.1 + l * B.1) < p := by
      have := mul_lt_mul_of_pos_left (show (x₀ + p * (c + s) / 2) - A.1 < p by nlinarith) m0
      have := mul_lt_mul_of_pos_left (show (x₀ + p * (c + s) / 2) - B.1 < p by nlinarith) l0; linarith
    generalize (1 - l) * A.1 + l * B.1 = y at *
    have z1 := mul_pos y0 s0; have z2 := mul_pos y0 c0
    have z3 := mul_lt_mul'' y1 s1 y0.le s0.le; have z4 := mul_lt_mul'' y1 c1 y0.le c0.le
    refine ⟨?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> simp only <;> linarith
  -- no point of S on the closure of P
  have clos : ∀ q ∈ S, |(q.1 - x₀) * c + (q.2 - y₀) * s| ≤ p / 2 → |(q.2 - y₀) * c - (q.1 - x₀) * s| ≤ p / 2 → False := by
    intro q qS h2 h3
    have cont : Continuous fun l : ℝ => (x₀ + (1 - l) * (q.1 - x₀), y₀ + (1 - l) * (q.2 - y₀)) := by fun_prop
    have at0 : (fun l : ℝ => (x₀ + (1 - l) * (q.1 - x₀), y₀ + (1 - l) * (q.2 - y₀))) 0 ∈ S := by
      have : (x₀ + (1 - (0:ℝ)) * (q.1 - x₀), y₀ + (1 - (0:ℝ)) * (q.2 - y₀)) = q := by ext <;> simp
      beta_reduce; rw [this]; exact qS
    have nb := (So.preimage cont).mem_nhds at0
    obtain ⟨ε, ε0, hε⟩ := Metric.mem_nhds_iff.1 nb
    obtain ⟨l, l0, l1⟩ := exists_between (lt_min ε0 one_pos)
    rw [lt_min_iff] at l1
    have mS := hε (show l ∈ Metric.ball (0:ℝ) ε by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos l0]; exact l1.1)
    refine no _ mS ?_
    have m0 : 0 < 1 - l := by linarith [l1.2]
    have hh : (1 - l) * (p / 2) < p / 2 := by have := mul_pos l0 hp; linarith
    refine ⟨?_, ?_⟩
    · have : (x₀ + (1 - l) * (q.1 - x₀) - x₀) * c + (y₀ + (1 - l) * (q.2 - y₀) - y₀) * s = (1 - l) * ((q.1 - x₀) * c + (q.2 - y₀) * s) := by ring
      simp only; rw [this, abs_mul, abs_of_pos m0]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h2 m0.le) hh
    · have : (y₀ + (1 - l) * (q.2 - y₀) - y₀) * c - (x₀ + (1 - l) * (q.1 - x₀) - x₀) * s = (1 - l) * ((q.2 - y₀) * c - (q.1 - x₀) * s) := by ring
      simp only; rw [this, abs_mul, abs_of_pos m0]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h3 m0.le) hh
  -- the two opposite pairs
  have opp1 : ∀ {A B}, A ∈ S → B ∈ S → A ∈ Tri (false, false) x₀ y₀ p c s → B ∈ Tri (true, true) x₀ y₀ p c s → False := by
    intro A B a b a' b'
    have a1 := a'.1; have a2 := a'.2; have b1 := b'.1; have b2 := b'.2
    simp only at a2 b2
    obtain ⟨l, l0, l1, hl⟩ := seg (v := 0) (show (A.1 - x₀) * c + (A.2 - y₀) * s < 0 by linarith) (show 0 < (B.1 - x₀) * c + (B.2 - y₀) * s by linarith)
    have mS := pt l l0 l1 a b
    have mB : ((1 - l) * A.1 + l * B.1, (1 - l) * A.2 + l * B.2) ∈ box x₀ y₀ p c s := by
      have := openSquare_convex x₀ y₀ (p * (c + s)) 1 0 a1 b1 (show 0 ≤ 1 - l by linarith) l0.le (by ring)
      have e : (1 - l) • A + l • B = ((1 - l) * A.1 + l * B.1, (1 - l) * A.2 + l * B.2) := by ext <;> simp
      rw [e] at this; exact this
    have f0 : ((1 - l) * A.1 + l * B.1 - x₀) * c + ((1 - l) * A.2 + l * B.2 - y₀) * s = 0 := by linarith
    rcases lt_or_ge (p / 2) (((1 - l) * A.1 + l * B.1 - x₀) * s - ((1 - l) * A.2 + l * B.2 - y₀) * c) with h | h
    · exact adj1 a mS a' ⟨mB, h⟩
    rcases lt_or_ge (((1 - l) * A.1 + l * B.1 - x₀) * s - ((1 - l) * A.2 + l * B.2 - y₀) * c) (-(p / 2)) with h' | h'
    · exact adj3 a mS a' ⟨mB, h'⟩
    · refine clos _ mS ?_ ?_
      · simp only; rw [f0, abs_zero]; linarith
      · simp only; rw [abs_le]; constructor <;> linarith
  have opp2 : ∀ {A B}, A ∈ S → B ∈ S → A ∈ Tri (false, true) x₀ y₀ p c s → B ∈ Tri (true, false) x₀ y₀ p c s → False := by
    intro A B a b a' b'
    have a1 := a'.1; have a2 := a'.2; have b1 := b'.1; have b2 := b'.2
    simp only at a2 b2
    obtain ⟨l, l0, l1, hl⟩ := seg (v := 0) (show (A.1 - x₀) * s - (A.2 - y₀) * c < 0 by linarith) (show 0 < (B.1 - x₀) * s - (B.2 - y₀) * c by linarith)
    have mS := pt l l0 l1 a b
    have mB : ((1 - l) * A.1 + l * B.1, (1 - l) * A.2 + l * B.2) ∈ box x₀ y₀ p c s := by
      have := openSquare_convex x₀ y₀ (p * (c + s)) 1 0 a1 b1 (show 0 ≤ 1 - l by linarith) l0.le (by ring)
      have e : (1 - l) • A + l • B = ((1 - l) * A.1 + l * B.1, (1 - l) * A.2 + l * B.2) := by ext <;> simp
      rw [e] at this; exact this
    have f0 : ((1 - l) * A.2 + l * B.2 - y₀) * c - ((1 - l) * A.1 + l * B.1 - x₀) * s = 0 := by linarith
    rcases lt_or_ge (p / 2) (((1 - l) * A.1 + l * B.1 - x₀) * c + ((1 - l) * A.2 + l * B.2 - y₀) * s) with h | h
    · exact adj2 a mS a' ⟨mB, h⟩
    rcases lt_or_ge (((1 - l) * A.1 + l * B.1 - x₀) * c + ((1 - l) * A.2 + l * B.2 - y₀) * s) (-(p / 2)) with h' | h'
    · exact adj3 mS a ⟨mB, h'⟩ a'
    · refine clos _ mS ?_ ?_
      · simp only; rw [abs_le]; constructor <;> linarith
      · simp only; rw [f0, abs_zero]; linarith
  obtain ⟨u, v⟩ := e; obtain ⟨u', v'⟩ := e'
  cases u <;> cases v <;> cases u' <;> cases v' <;> first
    | rfl
    | exact (adj1 A1 B1 A2 B2).elim | exact (adj1 B1 A1 B2 A2).elim | exact (adj2 A1 B1 A2 B2).elim | exact (adj2 B1 A1 B2 A2).elim
    | exact (adj3 A1 B1 A2 B2).elim | exact (adj3 B1 A1 B2 A2).elim | exact (adj4 A1 B1 A2 B2).elim | exact (adj4 B1 A1 B2 A2).elim
    | exact (opp1 A1 B1 A2 B2).elim | exact (opp1 B1 A1 B2 A2).elim | exact (opp2 A1 B1 A2 B2).elim | exact (opp2 B1 A1 B2 A2).elim

end one
end F10
