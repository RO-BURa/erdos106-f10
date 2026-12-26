/- Means of functions on [0, 1) over the points q / Q, Q → ∞. This replaces integrals. -/
import F10.Area
namespace F10
open Finset

/-- f is bounded on [0, 1), and its sum over the points q / Q, q < Q, is Q m up to a bounded error -/
def Mean (f : ℝ → ℝ) (m : ℝ) : Prop :=
  ∃ C, (∀ t, 0 ≤ t → t < 1 → |f t| ≤ C) ∧ ∀ Q : ℕ, 0 < Q → |∑ q ∈ range Q, f ((q:ℝ) / Q) - Q * m| ≤ C

theorem Mean.add {f g : ℝ → ℝ} {m n : ℝ} (hf : Mean f m) (hg : Mean g n) : Mean (fun t => f t + g t) (m + n) := by
  obtain ⟨C, a, b⟩ := hf; obtain ⟨D, a', b'⟩ := hg
  refine ⟨C + D, fun t h0 h1 => (abs_add_le _ _).trans (add_le_add (a t h0 h1) (a' t h0 h1)), fun Q hQ => ?_⟩
  have e : ∑ q ∈ range Q, (f ((q:ℝ) / Q) + g ((q:ℝ) / Q)) - Q * (m + n) = (∑ q ∈ range Q, f ((q:ℝ) / Q) - Q * m) + (∑ q ∈ range Q, g ((q:ℝ) / Q) - Q * n) := by
    rw [sum_add_distrib]; ring
  rw [e]; exact (abs_add_le _ _).trans (add_le_add (b Q hQ) (b' Q hQ))

theorem Mean.smul {f : ℝ → ℝ} {m : ℝ} (r : ℝ) (hf : Mean f m) : Mean (fun t => r * f t) (r * m) := by
  obtain ⟨C, a, b⟩ := hf
  refine ⟨|r| * C, fun t h0 h1 => ?_, fun Q hQ => ?_⟩
  · beta_reduce; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (a t h0 h1) (abs_nonneg _)
  · have e : ∑ q ∈ range Q, r * f ((q:ℝ) / Q) - Q * (r * m) = r * (∑ q ∈ range Q, f ((q:ℝ) / Q) - Q * m) := by rw [← mul_sum]; ring
    rw [e, abs_mul]; exact mul_le_mul_of_nonneg_left (b Q hQ) (abs_nonneg _)

theorem Mean.const (r : ℝ) : Mean (fun _ => r) r := by
  refine ⟨|r|, fun t _ _ => le_rfl, fun Q _ => ?_⟩
  simp

theorem Mean.sub {f g : ℝ → ℝ} {m n : ℝ} (hf : Mean f m) (hg : Mean g n) : Mean (fun t => f t - g t) (m - n) := by
  have := hf.add (hg.smul (-1))
  have e1 : (fun t => f t + -1 * g t) = fun t => f t - g t := by funext t; ring
  rw [e1] at this; rw [show m - n = m + -1 * n by ring]; exact this

theorem Mean.sum {α : Type} (S : Finset α) (f : α → ℝ → ℝ) (m : α → ℝ) (h : ∀ i ∈ S, Mean (f i) (m i)) : Mean (fun t => ∑ i ∈ S, f i t) (∑ i ∈ S, m i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Mean.const 0
  | insert a S ha ih =>
    have := (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))
    simpa [sum_insert ha] using this

/-- only the values on [0, 1) matter -/
theorem Mean.congr {f g : ℝ → ℝ} {m n : ℝ} (hf : Mean f m) (h : ∀ t, 0 ≤ t → t < 1 → f t = g t) (e : m = n) : Mean g n := by
  obtain ⟨C, a, b⟩ := hf
  refine ⟨C, fun t h0 h1 => by rw [← h t h0 h1]; exact a t h0 h1, fun Q hQ => ?_⟩
  have Q0 : (0:ℝ) < Q := by exact_mod_cast hQ
  have : ∑ q ∈ range Q, g ((q:ℝ) / Q) = ∑ q ∈ range Q, f ((q:ℝ) / Q) :=
    sum_congr rfl fun q hq => (h _ (by positivity) (by rw [div_lt_one Q0]; exact_mod_cast mem_range.1 hq)).symm
  rw [this, ← e]; exact b Q hQ

/-- comparison; finitely many values of t may be left out -/
theorem Mean.le {f g : ℝ → ℝ} {m n : ℝ} (hf : Mean f m) (hg : Mean g n) (E : Finset ℝ) (h : ∀ t, 0 ≤ t → t < 1 → t ∉ E → f t ≤ g t) : m ≤ n := by
  classical
  obtain ⟨C, a, b⟩ := hf; obtain ⟨D, a', b'⟩ := hg
  by_contra hcon; rw [not_le] at hcon
  have C0 : 0 ≤ C := (abs_nonneg _).trans (a 0 le_rfl one_pos)
  have D0 : 0 ≤ D := (abs_nonneg _).trans (a' 0 le_rfl one_pos)
  obtain ⟨Q, hQ⟩ := exists_nat_gt (((E.card : ℝ) * (C + D) + C + D) / (m - n))
  have mn : 0 < m - n := by linarith
  have Q0 : (0:ℝ) < Q := lt_of_le_of_lt (by positivity) hQ
  have Q1 : 0 < Q := by exact_mod_cast Q0
  rw [div_lt_iff₀ mn] at hQ
  have s : ∑ q ∈ range Q, (f ((q:ℝ) / Q) - g ((q:ℝ) / Q)) ≤ ∑ q ∈ range Q, (if (q:ℝ) / Q ∈ E then (C + D) else 0) := by
    refine sum_le_sum fun q hq => ?_
    have t0 : 0 ≤ (q:ℝ) / Q := by positivity
    have t1 : (q:ℝ) / Q < 1 := by rw [div_lt_one Q0]; exact_mod_cast mem_range.1 hq
    split_ifs with e
    · have := (abs_le.1 (a _ t0 t1)).2; have := (abs_le.1 (a' _ t0 t1)).1; linarith
    · have := h _ t0 t1 e; linarith
  have c : ∑ q ∈ range Q, (if (q:ℝ) / Q ∈ E then (C + D) else 0) ≤ E.card * (C + D) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (add_nonneg C0 D0)
    have : ((range Q).filter fun q : ℕ => (q:ℝ) / Q ∈ E).card ≤ E.card := by
      refine card_le_card_of_injOn (fun q : ℕ => (q:ℝ) / Q) (fun q hq => (mem_filter.1 hq).2) ?_
      intro q _ q' _ e
      have e' : (q:ℝ) / Q = (q':ℝ) / Q := e
      rw [div_left_inj₀ Q0.ne'] at e'; exact_mod_cast e'
    exact_mod_cast this
  rw [sum_sub_distrib] at s
  have b1 := (abs_le.1 (b Q Q1)).1; have b2 := (abs_le.1 (b' Q Q1)).2
  linarith

theorem mean_hit {x d : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) (h1 : x + d ≤ 1) : Mean (hit x d) d := by
  refine ⟨2, fun t _ _ => ?_, fun Q hQ => ?_⟩
  · unfold hit; split_ifs <;> norm_num
  · rw [abs_le]; have := hit_sum hQ hx h1; have := hit_sum' hQ hx hd h1; constructor <;> linarith

theorem mean_g {z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1) : Mean (fun t => g (t - z)) ((1 - z) ^ 2 / 2) := by
  refine ⟨1, fun t t0 t1 => ?_, fun Q hQ => ?_⟩
  · beta_reduce; rw [abs_of_nonneg (g_nonneg _)]; exact max_le (by linarith) zero_le_one
  have Q0 : (0:ℝ) < Q := by exact_mod_cast hQ
  have step : ∀ m : ℕ, (1 / Q : ℝ) * ∑ q ∈ range m, g ((q:ℝ) / Q - z) ≤ g ((m:ℝ) / Q - z) ^ 2 / 2 ∧
      g ((m:ℝ) / Q - z) ^ 2 / 2 ≤ (1 / Q : ℝ) * ∑ q ∈ range m, g ((q:ℝ) / Q - z) + m * ((1 / Q) ^ 2 / 2) := by
    intro m
    induction m with
    | zero => simp only [Nat.cast_zero, zero_div, range_zero, sum_empty, mul_zero, zero_mul]; rw [g_neg (by linarith)]; norm_num
    | succ m ih =>
      rw [sum_range_succ, mul_add]
      have := g_step (z := (m:ℝ) / Q - z) (h := 1 / Q) (by positivity)
      rw [show (m:ℝ) / Q - z + 1 / Q = ((m + 1 : ℕ) : ℝ) / Q - z by push_cast; ring] at this
      push_cast at this ⊢; constructor <;> linarith [ih.1, ih.2, this.1, this.2]
  obtain ⟨f1, f2⟩ := step Q
  rw [div_self Q0.ne', g_pos (by linarith)] at f1 f2
  have f1' := mul_le_mul_of_nonneg_left f1 Q0.le
  have f2' := mul_le_mul_of_nonneg_left f2 Q0.le
  have e3 : ∀ S : ℝ, (Q:ℝ) * (1 / Q * S) = S := by intro S; field_simp
  have e4 : (Q:ℝ) * (Q * ((1 / Q) ^ 2 / 2)) = 1 / 2 := by field_simp
  rw [e3] at f1'; rw [mul_add, e3, e4] at f2'
  rw [abs_le]; constructor <;> linarith

/-- an increasing triangle: (t - z) on [z, z + L) -/
theorem mean_inc {z L : ℝ} (z0 : 0 ≤ z) (L0 : 0 ≤ L) (z1 : z + L ≤ 1) : Mean (fun t => (t - z) * hit z L t) (L ^ 2 / 2) := by
  have h := ((mean_g z0 (by linarith)).sub (mean_g (z := z + L) (by linarith) z1)).sub ((mean_hit (x := z + L) (d := 1 - z - L) (by linarith) (by linarith) (by linarith)).smul L)
  refine h.congr (fun t t0 t1 => ?_) (by ring)
  unfold hit
  split_ifs with a b b
  · linarith [a.1, b.2]
  · rw [g_pos (z := t - z) (by linarith [a.1]), g_pos (z := t - (z + L)) (by linarith [a.1])]; ring
  · rw [g_pos (z := t - z) (by linarith [b.1]), g_neg (z := t - (z + L)) (by linarith [b.2])]; ring
  · have : t < z := by
      by_contra q; rw [not_lt] at q
      rcases lt_or_ge t (z + L) with w | w
      · exact b ⟨q, w⟩
      · exact a ⟨w, by linarith⟩
    rw [g_neg (by linarith), g_neg (by linarith)]; ring

/-- a decreasing triangle: (z + L - t) on [z, z + L) -/
theorem mean_dec {z L : ℝ} (z0 : 0 ≤ z) (L0 : 0 ≤ L) (z1 : z + L ≤ 1) : Mean (fun t => (z + L - t) * hit z L t) (L ^ 2 / 2) := by
  have h := ((mean_hit z0 L0 z1).smul L).sub (mean_inc z0 L0 z1)
  exact h.congr (fun t _ _ => by ring) (by ring)

theorem mean_chord {p c s X : ℝ} (hp : 0 < p) (c0 : 0 < c) (s0 : 0 < s) (h1 : c ^ 2 + s ^ 2 = 1) (X0 : 0 ≤ X) (X1 : X + p * (c + s) ≤ 1) :
    Mean (fun t => chord p c s (t - X)) (p ^ 2) := by
  have pc := mul_pos hp c0
  have ps := mul_pos hp s0
  have h := (((mean_g X0 (by linarith)).sub (mean_g (z := X + p * s) (by linarith) (by linarith))).sub (mean_g (z := X + p * c) (by linarith) (by linarith))).add
    (mean_g (z := X + p * (c + s)) (by linarith) X1)
  refine (h.smul (c / s + s / c)).congr (fun t _ _ => ?_) ?_
  · unfold chord
    rw [show t - (X + p * s) = t - X - p * s by ring, show t - (X + p * c) = t - X - p * c by ring, show t - (X + p * (c + s)) = t - X - p * (c + s) by ring]
  · have : (c / s + s / c) = 1 / (s * c) := by field_simp; linarith
    rw [this]; field_simp; ring
end F10
