/- Theorem 20: two, three or four tilted squares among k² + 1. -/
import F10.Several
import F10.Straighten
namespace F10
open Finset
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- the gains at one corner of a box, for upright squares each of which is outside or enters at its corner q i -/
theorem corner_sum {k : ℕ} (hk : 0 < k) {u v d : ι → ℝ} (U : Uprights u v d) {X Y P c s Γ : ℝ} (hP : 0 < P) (G : Good (k * P * s) (k * P * c) Γ)
    (q : ι → Bool × Bool) (hq : ∀ i, Outside X Y (P * (c + s)) (u i) (v i) (d i) ∨ At (q i).1 (q i).2 X Y P c s (u i) (v i) (d i)) (e : Bool × Bool) :
    ∑ i ∈ univ.filter (fun i => q i = e), ((k:ℝ) ^ 2 * (ov (u i) (d i) X (P * (c + s)) * ov (v i) (d i) Y (P * (c + s))) - (k * d i - 1) ^ 2) ≤ Γ := by
  classical
  have K : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨w, hw⟩ : ∃ w, w = P * (c + s) := ⟨_, rfl⟩
  rw [← hw] at hq ⊢
  obtain ⟨Gi, hG⟩ : ∃ Gi : ι → ℝ, Gi = fun i => (k:ℝ) ^ 2 * (ov (u i) (d i) X w * ov (v i) (d i) Y w) - (k * d i - 1) ^ 2 := ⟨_, rfl⟩
  have hGi : ∀ i, (k:ℝ) ^ 2 * (ov (u i) (d i) X w * ov (v i) (d i) Y w) - (k * d i - 1) ^ 2 = Gi i := fun i => by rw [hG]
  simp only [hGi]
  have hq2 : ∀ i, 0 < Gi i → At (q i).1 (q i).2 X Y P c s (u i) (v i) (d i) ∧ 0 < k * depth (q i).1 X w (u i) (d i) ∧ 0 < k * depth (q i).2 Y w (v i) (d i) ∧
      Gi i ≤ gain (k * depth (q i).1 X w (u i) (d i)) (k * depth (q i).2 Y w (v i) (d i)) (k * d i) := by
    intro i g
    have ox := ov_nonneg (u i) (d i) X w; have oy := ov_nonneg (v i) (d i) Y w
    have pp : 0 < ov (u i) (d i) X w * ov (v i) (d i) Y w := by
      rw [← hGi] at g
      have : 0 < (k:ℝ) ^ 2 * (ov (u i) (d i) X w * ov (v i) (d i) Y w) := by linarith [sq_nonneg (k * d i - 1)]
      exact pos_of_mul_pos_right this (by positivity)
    have px : 0 < ov (u i) (d i) X w := pos_of_mul_pos_left pp oy
    have py : 0 < ov (v i) (d i) Y w := pos_of_mul_pos_right pp ox
    rcases hq i with h | h
    · exfalso
      rcases h with h | h | h | h
      · rw [ov_out (.inl h)] at px; exact lt_irrefl _ px
      · rw [ov_out (.inr h)] at px; exact lt_irrefl _ px
      · rw [ov_out (.inl h)] at py; exact lt_irrefl _ py
      · rw [ov_out (.inr h)] at py; exact lt_irrefl _ py
    · obtain ⟨x1, x2⟩ := ov_le (q i).1 px
      obtain ⟨y1, y2⟩ := ov_le (q i).2 py
      refine ⟨h, mul_pos K (by linarith), mul_pos K (by linarith), ?_⟩
      rw [← hGi]; unfold gain
      have m1 : k * ov (u i) (d i) X w ≤ min (k * depth (q i).1 X w (u i) (d i)) (k * d i) := le_min (mul_le_mul_of_nonneg_left x1 K.le) (mul_le_mul_of_nonneg_left x2 K.le)
      have m2 : k * ov (v i) (d i) Y w ≤ min (k * depth (q i).2 Y w (v i) (d i)) (k * d i) := le_min (mul_le_mul_of_nonneg_left y1 K.le) (mul_le_mul_of_nonneg_left y2 K.le)
      have := mul_le_mul m1 m2 (mul_pos K py).le ((mul_pos K px).le.trans m1)
      linarith
  have r1 : ∑ i ∈ univ.filter (fun i => q i = e), Gi i ≤ ∑ i ∈ univ.filter (fun i => q i = e ∧ 0 < Gi i), Gi i := by
    rw [sum_filter, sum_filter]
    refine sum_le_sum fun i _ => ?_
    by_cases h1 : q i = e <;> by_cases h2 : 0 < Gi i <;> simp [h1, h2]
    exact not_lt.1 h2
  refine r1.trans ?_
  have r2 : ∑ i ∈ univ.filter (fun i => q i = e ∧ 0 < Gi i), Gi i ≤ ∑ i ∈ univ.filter (fun i => q i = e ∧ 0 < Gi i),
      gain (k * depth e.1 X w (u i) (d i)) (k * depth e.2 Y w (v i) (d i)) (k * d i) := by
    refine sum_le_sum fun i hi => ?_
    rw [mem_filter] at hi; obtain ⟨_, rfl, h2⟩ := hi; exact (hq2 i h2).2.2.2
  refine r2.trans ?_
  have sepg : ∀ (f : Bool) (u' : ι → ℝ) (X' : ℝ) i j, u' i + d i ≤ u' j ∨ u' j + d j ≤ u' i →
      k * depth f X' w (u' i) (d i) ≤ k * depth f X' w (u' j) (d j) - k * d j ∨ k * depth f X' w (u' j) (d j) ≤ k * depth f X' w (u' i) (d i) - k * d i := by
    intro f u' X' i j h
    rw [← mul_sub, ← mul_sub, mul_le_mul_iff_right₀ K, mul_le_mul_iff_right₀ K]
    cases f <;> simp only [depth, Bool.false_eq_true, ite_false, ite_true]
    · exact h.imp (fun h => by linarith) (fun h => by linarith)
    · exact h.symm.imp (fun h => by linarith) (fun h => by linarith)
  have sep : ∀ i ∈ univ.filter (fun i => q i = e ∧ 0 < Gi i), ∀ j ∈ univ.filter (fun i => q i = e ∧ 0 < Gi i), i ≠ j →
      (k * depth e.1 X w (u i) (d i) ≤ k * depth e.1 X w (u j) (d j) - k * d j ∨ k * depth e.1 X w (u j) (d j) ≤ k * depth e.1 X w (u i) (d i) - k * d i) ∨
      (k * depth e.2 Y w (v i) (d i) ≤ k * depth e.2 Y w (v j) (d j) - k * d j ∨ k * depth e.2 Y w (v j) (d j) ≤ k * depth e.2 Y w (v i) (d i) - k * d i) :=
    fun i _ j _ hij => (U.sep i j hij).imp (sepg _ u X i j) (sepg _ v Y i j)
  have kk : (0:ℝ) < k * (k * P) := mul_pos K (mul_pos K hP)
  by_cases ex : xor e.1 e.2 = true
  · refine corner_gain G.symm _ _ _ _ (fun i hi => ?_) sep
    rw [mem_filter] at hi; obtain ⟨_, rfl, h2⟩ := hi
    obtain ⟨a1, a2, a3, a4⟩ := hq2 i h2
    refine ⟨mul_pos K (U.pos i), a2, a3, ?_, lt_of_lt_of_le h2 a4⟩
    unfold At at a1; rw [← hw, ite_eq_left ex] at a1
    have := mul_le_mul_of_nonneg_left a1 kk.le; linarith
  · refine corner_gain G _ _ _ _ (fun i hi => ?_) sep
    rw [mem_filter] at hi; obtain ⟨_, rfl, h2⟩ := hi
    obtain ⟨a1, a2, a3, a4⟩ := hq2 i h2
    refine ⟨mul_pos K (U.pos i), a2, a3, ?_, lt_of_lt_of_le h2 a4⟩
    unfold At at a1; rw [← hw, ite_eq_right ex] at a1
    have := mul_le_mul_of_nonneg_left a1 kk.le; linarith

variable {x y d : ι → ℝ} {a b p c s : κ → ℝ}

omit [Fintype ι] [Fintype κ] in
theorem Tilted.corner_of (H : Tilted x y d a b p c s) (j : κ) : ∃ q : ι → Bool × Bool, ∀ i,
    Outside (a j - p j * (c j + s j) / 2) (b j - p j * (c j + s j) / 2) (p j * (c j + s j)) (x i - d i / 2) (y i - d i / 2) (d i) ∨
      At (q i).1 (q i).2 (a j - p j * (c j + s j) / 2) (b j - p j * (c j + s j) / 2) (p j) (c j) (s j) (x i - d i / 2) (y i - d i / 2) (d i) := by
  have : ∀ i, ∃ q : Bool × Bool, Outside (a j - p j * (c j + s j) / 2) (b j - p j * (c j + s j) / 2) (p j * (c j + s j)) (x i - d i / 2) (y i - d i / 2) (d i) ∨
      At q.1 q.2 (a j - p j * (c j + s j) / 2) (b j - p j * (c j + s j) / 2) (p j) (c j) (s j) (x i - d i / 2) (y i - d i / 2) (d i) := by
    intro i
    rcases (H.one j).enters i with h | ⟨fx, fy, h⟩
    · exact ⟨(false, false), .inl h⟩
    · exact ⟨(fx, fy), .inr h⟩
  choose q hq using this
  exact ⟨q, hq⟩

/-- areas only -/
theorem Tilted.base {k : ℕ} (H : Tilted x y d a b p c s) (j : κ) :
    2 * ∑ i, k * d i - Fintype.card ι + ∑ l, (k * p l) ^ 2 ≤ (k:ℝ) ^ 2 := by
  classical
  obtain ⟨q, hq⟩ := H.corner_of j
  have A := H.area j (fun _ => False) (fun _ h => h.elim) q hq
  simp only [ite_false, sum_const_zero, add_zero] at A
  have A' := mul_le_mul_of_nonneg_left A (show (0:ℝ) ≤ k ^ 2 by positivity)
  have e1 : ∑ l, ((k:ℝ) * p l) ^ 2 = k ^ 2 * ∑ l, p l ^ 2 := by rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
  have e2 : 0 ≤ ∑ i, ((k:ℝ) * d i - 1) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have e3 : ∑ i, ((k:ℝ) * d i - 1) ^ 2 = k ^ 2 * ∑ i, d i ^ 2 - 2 * ∑ i, k * d i + Fintype.card ι := by
    have : (Fintype.card ι : ℝ) = ∑ _i : ι, (1:ℝ) := by simp
    rw [this, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [e1]; linarith

/-- areas with the waste at the free corners of the box of P_j -/
theorem Tilted.waste {k : ℕ} (hk : 0 < k) (H : Tilted x y d a b p c s) (j : κ)
    (G : Good (k * p j * s j) (k * p j * c j) ((k * p j * s j) * (k * p j * c j) / 4)) :
    2 * ∑ i, k * d i - Fintype.card ι + ∑ l, (k * p l) ^ 2 + (5 - Fintype.card κ) * ((k * p j) ^ 2 * (c j * s j)) / 4 ≤ (k:ℝ) ^ 2 := by
  classical
  obtain ⟨q, hq⟩ := H.corner_of j
  obtain ⟨free, hfree⟩ : ∃ free : Bool × Bool → Prop, free = fun e => ∀ l, l ≠ j → Disjoint (openSquare (a l) (b l) (p l) (c l) (s l)) (Tri e (a j) (b j) (p j) (c j) (s j)) := ⟨_, rfl⟩
  have hf : ∀ e, free e → ∀ l, l ≠ j → Disjoint (openSquare (a l) (b l) (p l) (c l) (s l)) (Tri e (a j) (b j) (p j) (c j) (s j)) := by rw [hfree]; exact fun _ h => h
  -- at most card κ - 1 blocked corners
  have cnt : 5 ≤ (univ.filter free).card + Fintype.card κ := by
    have bl : (univ.filter fun e => ¬ free e).card ≤ (univ.erase j).card := by
      have ch : ∀ e : Bool × Bool, ∃ l, ¬ free e → l ≠ j ∧ ¬ Disjoint (openSquare (a l) (b l) (p l) (c l) (s l)) (Tri e (a j) (b j) (p j) (c j) (s j)) := by
        intro e
        by_cases h : free e
        · exact ⟨j, fun n => absurd h n⟩
        · rw [hfree] at h; beta_reduce at h; push Not at h
          obtain ⟨l, h1, h2⟩ := h; exact ⟨l, fun _ => ⟨h1, h2⟩⟩
      choose f hf' using ch
      refine card_le_card_of_injOn f (fun e he => mem_coe.2 (mem_erase.2 ⟨(hf' e (mem_filter.1 (mem_coe.1 he)).2).1, mem_univ _⟩)) ?_
      intro e he e' he' ee
      have h1 := hf' e (mem_filter.1 (mem_coe.1 he)).2
      have h2 := hf' e' (mem_filter.1 (mem_coe.1 he')).2
      rw [← ee] at h2
      obtain ⟨A, A1, A2⟩ := Set.not_disjoint_iff.1 h1.2
      obtain ⟨B, B1, B2⟩ := Set.not_disjoint_iff.1 h2.2
      exact one_triangle (H.hp j) (H.hc j) (H.hs j) (H.unit j) (openSquare_open _ _ _ _ _) (openSquare_convex _ _ _ _ _) (H.disjT _ _ h1.1) A1 A2 B1 B2
    have t := card_filter_add_card_filter_not (s := (univ : Finset (Bool × Bool))) free
    rw [card_erase_of_mem (mem_univ j), card_univ] at bl
    have c4 : (univ : Finset (Bool × Bool)).card = 4 := by decide
    have : 0 < Fintype.card κ := Fintype.card_pos_iff.2 ⟨j⟩
    omega
  have A := H.area j free hf q hq
  obtain ⟨M, hM⟩ : ∃ M, M = (k * p j) ^ 2 * (c j * s j) := ⟨_, rfl⟩
  have M0 : 0 < M := by
    rw [hM]; have := H.hp j; have := H.hc j; have := H.hs j; have : (0:ℝ) < k := by exact_mod_cast hk
    positivity
  have eΓ : (k * p j * s j) * (k * p j * c j) / 4 = M / 4 := by rw [hM]; ring
  rw [eΓ] at G
  have U := (H.one j).uprights
  have CS := corner_sum hk U (H.hp j) G q hq
  obtain ⟨C, hC⟩ : ∃ C : ι → ℝ, C = fun i => (k:ℝ) ^ 2 * (ov (x i - d i / 2) (d i) (a j - p j * (c j + s j) / 2) (p j * (c j + s j)) * ov (y i - d i / 2) (d i) (b j - p j * (c j + s j) / 2) (p j * (c j + s j))) := ⟨_, rfl⟩
  have hC' : ∀ i, (k:ℝ) ^ 2 * (ov (x i - d i / 2) (d i) (a j - p j * (c j + s j) / 2) (p j * (c j + s j)) * ov (y i - d i / 2) (d i) (b j - p j * (c j + s j) / 2) (p j * (c j + s j))) = C i := fun i => by rw [hC]
  simp only [hC'] at CS
  have A' := mul_le_mul_of_nonneg_left A (show (0:ℝ) ≤ k ^ 2 by positivity)
  have f1 : (k:ℝ) ^ 2 * ∑ i, (if free (q i) then ov (x i - d i / 2) (d i) (a j - p j * (c j + s j) / 2) (p j * (c j + s j)) * ov (y i - d i / 2) (d i) (b j - p j * (c j + s j) / 2) (p j * (c j + s j)) else 0)
      = ∑ i, (if free (q i) then C i else 0) := by
    rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
    split_ifs; exacts [hC' i, mul_zero _]
  have f2 : (k:ℝ) ^ 2 * ∑ e, (if free e then p j ^ 2 * (c j * s j) / 2 else 0) = (univ.filter free).card * (M / 2) := by
    rw [mul_sum, hM]
    rw [show ((univ.filter free).card : ℝ) * ((k * p j) ^ 2 * (c j * s j) / 2) = ∑ e ∈ univ.filter free, ((k * p j) ^ 2 * (c j * s j) / 2) by rw [sum_const, nsmul_eq_mul], sum_filter]
    refine sum_congr rfl fun e _ => ?_
    split_ifs <;> ring
  have f3 : ∑ i, (if free (q i) then C i else 0) - ∑ i, ((k:ℝ) * d i - 1) ^ 2 ≤ (univ.filter free).card * (M / 4) := by
    have g1 : ∑ i, (if free (q i) then C i else 0) - ∑ i, ((k:ℝ) * d i - 1) ^ 2 ≤ ∑ i, (if free (q i) then C i - (k * d i - 1) ^ 2 else 0) := by
      rw [← sum_sub_distrib]; refine sum_le_sum fun i _ => ?_
      split_ifs; exacts [le_rfl, by linarith [sq_nonneg (k * d i - 1)]]
    refine g1.trans ?_
    rw [← sum_fiberwise univ q]
    have g2 : ∀ e : Bool × Bool, ∑ i ∈ univ.filter (fun i => q i = e), (if free (q i) then C i - (k * d i - 1) ^ 2 else 0) ≤ if free e then M / 4 else 0 := by
      intro e
      by_cases h : free e
      · rw [ite_eq_left h]
        refine le_trans (le_of_eq (sum_congr rfl fun i hi => ?_)) (CS e)
        rw [(mem_filter.1 hi).2, ite_eq_left h]
      · rw [ite_eq_right h]
        refine le_of_eq (sum_eq_zero fun i hi => ?_)
        rw [(mem_filter.1 hi).2, ite_eq_right h]
    refine (sum_le_sum fun e _ => g2 e).trans (le_of_eq ?_)
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  have e1 : ∑ l, ((k:ℝ) * p l) ^ 2 = k ^ 2 * ∑ l, p l ^ 2 := by rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
  have e3 : ∑ i, ((k:ℝ) * d i - 1) ^ 2 = k ^ 2 * ∑ i, d i ^ 2 - 2 * ∑ i, k * d i + Fintype.card ι := by
    have : (Fintype.card ι : ℝ) = ∑ _i : ι, (1:ℝ) := by simp
    rw [this, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  have cnt' : (5:ℝ) ≤ (univ.filter free).card + Fintype.card κ := by exact_mod_cast cnt
  have := mul_le_mul_of_nonneg_right (show (5:ℝ) - Fintype.card κ ≤ (univ.filter free).card by linarith) (show 0 ≤ M / 4 by linarith)
  rw [mul_add, mul_add, f2, mul_add, f1] at A'
  rw [e1, ← hM]; linarith

theorem inner_sub {x₀ y₀ q c s : ℝ} (q0 : 0 < q) (c0 : 0 < c) (s0 : 0 < s) : openSquare x₀ y₀ q 1 0 ⊆ openSquare x₀ y₀ (q * (c + s)) c s := by
  intro z hz
  obtain ⟨⟨z1, z2⟩, z3, z4⟩ := mem_upright.1 hz
  have a1 := mul_lt_mul_of_pos_right z1 c0; have a2 := mul_lt_mul_of_pos_right z2 c0
  have a3 := mul_lt_mul_of_pos_right z3 s0; have a4 := mul_lt_mul_of_pos_right z4 s0
  have a5 := mul_lt_mul_of_pos_right z1 s0; have a6 := mul_lt_mul_of_pos_right z2 s0
  have a7 := mul_lt_mul_of_pos_right z3 c0; have a8 := mul_lt_mul_of_pos_right z4 c0
  refine ⟨?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> linarith

/-- every tilted square is replaced by an upright one inside it -/
theorem Tilted.inner {k : ℕ} (hk : 0 < k) (H : Tilted x y d a b p c s) (hcard : Fintype.card ι + Fintype.card κ = k ^ 2 + 1) :
    ∑ i, d i + ∑ l, p l / (c l + s l) ≤ k := by
  have sub : ∀ l, openSquare (a l) (b l) (p l / (c l + s l)) 1 0 ⊆ openSquare (a l) (b l) (p l) (c l) (s l) := by
    intro l
    have u0 := add_pos (H.hc l) (H.hs l)
    have := inner_sub (x₀ := a l) (y₀ := b l) (div_pos (H.hp l) u0) (H.hc l) (H.hs l)
    rwa [div_mul_cancel₀ _ u0.ne'] at this
  have := upright_total (ι := ι ⊕ κ) hk (x := Sum.elim x a) (y := Sum.elim y b) (d := Sum.elim d fun l => p l / (c l + s l))
    (by rintro (i | l); exacts [H.hd i, div_pos (H.hp l) (add_pos (H.hc l) (H.hs l))]) (by rw [Fintype.card_sum]; exact hcard)
    (by rintro (i | l); exacts [H.inside i, fun q hq => H.insideT l q (sub l hq)])
    (by
      rintro (i | l) (j | m) hne
      · exact H.disj i j (fun e => hne (by rw [e]))
      · exact (H.disjX i m).mono_right (sub m)
      · exact ((H.disjX j l).mono_right (sub l)).symm
      · exact ((H.disjT l m (fun e => hne (by rw [e]))).mono_left (sub l)).mono_right (sub m))
  rw [Fintype.sum_sum_type] at this
  simpa using this

theorem good_mid {A B : ℝ} (a0 : 0 < A) (b0 : 0 < B) (q : A ^ 2 + B ^ 2 ≤ 2.0947) (hf : 2 * (A * B) ≤ A + B) : Good A B (A * B / 4) := by
  have m : A * B ≤ 1.05 := by linarith [sq_nonneg (A - B)]
  have ex : ∀ {a b : ℝ}, 0 < a → a ^ 2 + b ^ 2 ≤ 2.0947 → a * (8 * b + a * b - 12) ≤ 0 := by
    intro a b a0 q
    refine mul_nonpos_of_nonneg_of_nonpos a0.le ?_
    nlinarith [sq_nonneg (5.8 * a - b), sq_nonneg (b - 1.41)]
  have q' : B ^ 2 + A ^ 2 ≤ 2.0947 := by linarith
  have x1 := ex a0 q; have x2 := ex b0 q'
  exact ⟨a0, b0, by linarith, hf, two_of a0 b0 (by linarith) (by linarith), two_of b0 a0 (by linarith) (by linarith), le_rfl, by linarith, by linarith⟩

omit [Fintype ι] [Fintype κ] in
theorem Tilted.shrink (H : Tilted x y d a b p c s) {p' : κ → ℝ} (h0 : ∀ l, 0 < p' l) (h1 : ∀ l, p' l ≤ p l) : Tilted x y d a b p' c s := by
  have sub : ∀ l, openSquare (a l) (b l) (p' l) (c l) (s l) ⊆ openSquare (a l) (b l) (p l) (c l) (s l) := fun l z hz =>
    ⟨lt_of_lt_of_le hz.1 (by linarith [h1 l]), lt_of_lt_of_le hz.2 (by linarith [h1 l])⟩
  exact ⟨H.hd, h0, H.hc, H.hs, H.unit, H.inside, fun l z hz => H.insideT l z (sub l hz), H.disj,
    fun l m h => ((H.disjT l m h).mono_left (sub l)).mono_right (sub m), fun i l => (H.disjX i l).mono_right (sub l)⟩

/-- the one-variable step: a quadratic in K -/
theorem quad {K u μ α β : ℝ} (u1 : 1 ≤ u) (α0 : 0 ≤ α) (h : ((1 + μ) * u - μ) ^ 2 ≤ (2 * β + 1) * u ^ 2 * (1 + α * (u ^ 2 - 1))) :
    μ * (K - K / u) - (K - 1) ^ 2 / 2 - α * (K ^ 2 * ((u ^ 2 - 1) / 2)) ≤ β := by
  have u0 : 0 < u := by linarith
  obtain ⟨W, hW⟩ : ∃ W, W = 1 + α * (u ^ 2 - 1) := ⟨_, rfl⟩
  have W1 : 1 ≤ W := by rw [hW]; have := mul_nonneg α0 (show 0 ≤ u ^ 2 - 1 by nlinarith); linarith
  rw [← hW] at h
  obtain ⟨z, hz⟩ : ∃ z, z = 1 + μ - μ / u := ⟨_, rfl⟩
  have e1 : ((1 + μ) * u - μ) ^ 2 = u ^ 2 * z ^ 2 := by rw [hz]; field_simp
  rw [e1] at h
  have h' : z ^ 2 ≤ (2 * β + 1) * W := le_of_mul_le_mul_left (show u ^ 2 * z ^ 2 ≤ u ^ 2 * ((2 * β + 1) * W) by linarith) (by positivity)
  have e2 : μ * (K - K / u) - (K - 1) ^ 2 / 2 - α * (K ^ 2 * ((u ^ 2 - 1) / 2)) = z * K - K ^ 2 * W / 2 - 1 / 2 := by rw [hz, hW]; field_simp; ring
  rw [e2]
  refine le_of_mul_le_mul_left ?_ (show 0 < W by linarith)
  linarith [sq_nonneg (W * K - z)]

/-- from the bounds for each box to the total -/
theorem Tilted.assemble {k : ℕ} (hk : 0 < k) (H : Tilted x y d a b p c s) (hcard : Fintype.card ι + Fintype.card κ = k ^ 2 + 1) [Nonempty κ]
    (G : ∀ j, Good (k * p j * s j) (k * p j * c j) ((k * p j * s j) * (k * p j * c j) / 4)) {μ β C : ℝ} (μ0 : 0 ≤ μ) (N5 : (Fintype.card κ : ℝ) ≤ 5)
    (hC : (1 + μ) * C = Fintype.card κ * β + 1 / 2)
    (h : ∀ u : ℝ, 1 ≤ u → u ≤ 1.4143 → ((1 + μ) * u - μ) ^ 2 ≤ (2 * β + 1) * u ^ 2 * (1 + (5 - Fintype.card κ) / (8 * Fintype.card κ) * (u ^ 2 - 1))) :
    k * (∑ i, d i + ∑ l, p l) - k ^ 2 ≤ C := by
  have K : (0:ℝ) < k := by exact_mod_cast hk
  have N0 : (0:ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hc' : (Fintype.card ι : ℝ) = k ^ 2 + 1 - Fintype.card κ := by have : (Fintype.card ι : ℝ) + Fintype.card κ = k ^ 2 + 1 := by exact_mod_cast hcard
                                                                     linarith
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Fintype.card κ := ⟨_, rfl⟩
  rw [← hN] at N0 N5 hC h hc'
  obtain ⟨M, hM⟩ : ∃ M : κ → ℝ, M = fun j => (k * p j) ^ 2 * (c j * s j) := ⟨_, rfl⟩
  have W := fun j => H.waste hk j (G j)
  have hM' : ∀ j, (k * p j) ^ 2 * (c j * s j) = M j := fun j => by rw [hM]
  simp only [hM', ← hN] at W
  -- mean over the boxes
  have W1 := sum_le_sum fun j (_ : j ∈ (univ : Finset κ)) => W j
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← hN] at W1
  have W2 : ∑ j, (5 - N) * M j / 4 = (5 - N) / 4 * ∑ j, M j := by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [W2] at W1
  have W3 : 2 * ∑ i, k * d i - Fintype.card ι + ∑ l, (k * p l) ^ 2 + (5 - N) / (4 * N) * ∑ j, M j ≤ (k:ℝ) ^ 2 := by
    refine le_of_mul_le_mul_left ?_ N0
    have : N * ((5 - N) / (4 * N) * ∑ j, M j) = (5 - N) / 4 * ∑ j, M j := by field_simp
    linarith
  -- inner squares
  have I := mul_le_mul_of_nonneg_left (H.inner hk hcard) K.le
  -- one variable for each tilted square
  have um : ∀ l, (c l + s l) ^ 2 = 1 + 2 * (c l * s l) := fun l => by linarith [H.unit l]
  have T : ∀ l, μ * (k * p l - k * p l / (c l + s l)) - (k * p l - 1) ^ 2 / 2 - (5 - N) / (8 * N) * M l ≤ β := by
    intro l
    have u1 : 1 ≤ c l + s l := sum_ge_one (H.hc l).le (H.hs l).le (H.unit l)
    have u2 : c l + s l ≤ 1.4143 := by
      by_contra q; rw [not_le] at q; nlinarith [sq_nonneg (c l - s l), um l, H.unit l]
    have := quad (K := k * p l) u1 (div_nonneg (by linarith) (by linarith)) (h _ u1 u2)
    rw [show ((c l + s l) ^ 2 - 1) / 2 = c l * s l by rw [um l]; ring, hM' l] at this
    exact this
  have TS := sum_le_sum fun l (_ : l ∈ (univ : Finset κ)) => T l
  simp only [sum_const, card_univ, nsmul_eq_mul, ← hN] at TS
  have TS2 : ∑ l, (μ * (k * p l - k * p l / (c l + s l)) - (k * p l - 1) ^ 2 / 2 - (5 - N) / (8 * N) * M l) =
      μ * (k * ∑ l, p l - k * ∑ l, p l / (c l + s l)) - (∑ l, (k * p l) ^ 2 - 2 * (k * ∑ l, p l) + N) / 2 - (5 - N) / (8 * N) * ∑ l, M l := by
    have e : ∑ l, (k * p l - 1) ^ 2 = ∑ l, (k * p l) ^ 2 - 2 * (k * ∑ l, p l) + N := by
      have : N = ∑ _l : κ, (1:ℝ) := by rw [hN]; simp
      rw [this, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun l _ => by ring
    have e2 : ∑ l, (k * p l - 1) ^ 2 / 2 = (∑ l, (k * p l - 1) ^ 2) / 2 := by simp only [div_eq_mul_inv, sum_mul]
    have e3 : ∑ l, k * p l / (c l + s l) = k * ∑ l, p l / (c l + s l) := by rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
    rw [← e, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, e2, e3, ← mul_sum]
  rw [TS2] at TS
  have dk : ∑ i, k * d i = k * ∑ i, d i := by rw [mul_sum]
  rw [dk, hc'] at W3
  have w4 : (5 - N) / (4 * N) * ∑ j, M j = 2 * ((5 - N) / (8 * N) * ∑ j, M j) := by field_simp; ring
  rw [w4] at W3
  refine le_of_mul_le_mul_left ?_ (show 0 < 1 + μ by linarith)
  have I2 := mul_le_mul_of_nonneg_left I μ0
  rw [hC]; linarith

/-- the size of one tilted square, if the total is large -/
theorem Tilted.size {k : ℕ} (H : Tilted x y d a b p c s) (hcard : Fintype.card ι + Fintype.card κ = k ^ 2 + 1) (j : κ) :
    (k * p j - 1) ^ 2 ≤ 1 - 2 * (k * (∑ i, d i + ∑ l, p l) - k ^ 2) := by
  have hc' : (Fintype.card ι : ℝ) + Fintype.card κ = k ^ 2 + 1 := by exact_mod_cast hcard
  have B := H.base (k := k) j
  have e : ∑ l, (k * p l - 1) ^ 2 = ∑ l, (k * p l) ^ 2 - 2 * (k * ∑ l, p l) + Fintype.card κ := by
    have : (Fintype.card κ : ℝ) = ∑ _l : κ, (1:ℝ) := by simp
    rw [this, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun l _ => by ring
  have one := single_le_sum (f := fun l => (k * p l - 1) ^ 2) (fun l _ => sq_nonneg _) (mem_univ j)
  beta_reduce at one
  have dk : ∑ i, k * d i = k * ∑ i, d i := by rw [mul_sum]
  rw [dk] at B
  linarith

omit [Fintype ι] [Fintype κ] in
theorem Tilted.good (H : Tilted x y d a b p c s) {k : ℕ} (hk : 0 < k) (j : κ) (h1 : (k * p j) ^ 2 ≤ 2.0947) (h2 : 2 * (k * p j) * (c j * s j) ≤ c j + s j) :
    Good (k * p j * s j) (k * p j * c j) ((k * p j * s j) * (k * p j * c j) / 4) := by
  have K : 0 < k * p j := mul_pos (by exact_mod_cast hk) (H.hp j)
  refine good_mid (mul_pos K (H.hs j)) (mul_pos K (H.hc j)) ?_ ?_
  · have : (k * p j * s j) ^ 2 + (k * p j * c j) ^ 2 = (k * p j) ^ 2 * (c j ^ 2 + s j ^ 2) := by ring
    rw [this, H.unit j, mul_one]; exact h1
  · have := mul_le_mul_of_nonneg_left h2 K.le; linarith

theorem half_small {K u m : ℝ} (K0 : 0 < K) (KU : K ^ 2 ≤ 2) (u1 : 1 ≤ u) (um : u ^ 2 = 1 + 2 * m) (m1 : m ≤ 1 / 2) (m0 : 0 < m) : 2 * K * m ≤ u := by
  by_contra q; rw [not_le] at q
  have h := mul_self_lt_mul_self (show 0 ≤ u by linarith) q
  have h2 := mul_le_mul_of_nonneg_right KU (mul_nonneg m0.le m0.le)
  nlinarith

theorem cs_half {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : c * s ≤ 1 / 2 := by linarith [sq_nonneg (c - s)]

theorem back {k : ℕ} (hk : 0 < k) {S C : ℝ} (h : k * S - k ^ 2 ≤ C) : S ≤ k + C / k := by
  have K : (0:ℝ) < k := by exact_mod_cast hk
  rw [show (k:ℝ) + C / k = (k * k + C) / k by field_simp, le_div_iff₀ K]; linarith

/-- **Theorem 20, three tilted squares.** -/
theorem three_tilted {k : ℕ} (hk : 0 < k) (H : Tilted x y d a b p c s) (h3 : Fintype.card κ = 3) (hcard : Fintype.card ι + 3 = k ^ 2 + 1) :
    ∑ i, d i + ∑ l, p l ≤ k + 0.453 / k := by
  refine back hk ?_
  by_contra con; rw [not_le] at con
  have hcard' : Fintype.card ι + Fintype.card κ = k ^ 2 + 1 := by rw [h3]; exact hcard
  have : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  have G : ∀ j, Good (k * p j * s j) (k * p j * c j) ((k * p j * s j) * (k * p j * c j) / 4) := by
    intro j
    have sz := H.size hcard' j
    have K : 0 < k * p j := mul_pos (by exact_mod_cast hk) (H.hp j)
    have K2 : k * p j ≤ 1.4 := by by_contra q; rw [not_le] at q; nlinarith
    exact H.good hk j (by nlinarith) (half_small K (by nlinarith) (sum_ge_one (H.hc j).le (H.hs j).le (H.unit j)) (by linarith [H.unit j]) (cs_half (H.unit j)) (mul_pos (H.hc j) (H.hs j)))
  have c3 : (Fintype.card κ : ℝ) = 3 := by exact_mod_cast h3
  have := H.assemble hk hcard' G (μ := 0.135) (β := 0.014155 / 3) (C := 0.453) (by norm_num) (by rw [c3]; norm_num) (by rw [c3]; norm_num) (by
    intro u u1 u2; rw [c3]
    have f := mul_nonneg (sq_nonneg (u - 1.18)) (show 0 ≤ 0.0841 * u ^ 2 + 0.1985 * u - 0.0116 by nlinarith)
    nlinarith)
  linarith

/-- **Theorem 20, four tilted squares.** -/
theorem four_tilted {k : ℕ} (hk : 0 < k) (H : Tilted x y d a b p c s) (h4 : Fintype.card κ = 4) (hcard : Fintype.card ι + 4 = k ^ 2 + 1) :
    ∑ i, d i + ∑ l, p l ≤ k + 0.482 / k := by
  refine back hk ?_
  by_contra con; rw [not_le] at con
  have hcard' : Fintype.card ι + Fintype.card κ = k ^ 2 + 1 := by rw [h4]; exact hcard
  have : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  have G : ∀ j, Good (k * p j * s j) (k * p j * c j) ((k * p j * s j) * (k * p j * c j) / 4) := by
    intro j
    have sz := H.size hcard' j
    have K : 0 < k * p j := mul_pos (by exact_mod_cast hk) (H.hp j)
    have K2 : k * p j ≤ 1.4 := by by_contra q; rw [not_le] at q; nlinarith
    exact H.good hk j (by nlinarith) (half_small K (by nlinarith) (sum_ge_one (H.hc j).le (H.hs j).le (H.unit j)) (by linarith [H.unit j]) (cs_half (H.unit j)) (mul_pos (H.hc j) (H.hs j)))
  have c4 : (Fintype.card κ : ℝ) = 4 := by exact_mod_cast h4
  have := H.assemble hk hcard' G (μ := 0.046) (β := 0.004172 / 4) (C := 0.482) (by norm_num) (by rw [c4]; norm_num) (by rw [c4]; norm_num) (by
    intro u u1 u2; rw [c4]
    have f := mul_nonneg (sq_nonneg (u - 1.14)) (show 0 ≤ 0.0313151875 * u ^ 2 + 0.0713986275 * u - 0.001253534475 by nlinarith)
    linarith)
  linarith

/-- **Theorem 20, two tilted squares.** -/
theorem two_tilted {k : ℕ} (hk : 0 < k) (H : Tilted x y d a b p c s) (h2 : Fintype.card κ = 2) (hcard : Fintype.card ι + 2 = k ^ 2 + 1) :
    ∑ i, d i + ∑ l, p l ≤ k + 0.4 / k := by
  refine back hk ?_
  by_contra con; rw [not_le] at con
  have K0 : (0:ℝ) < k := by exact_mod_cast hk
  have hcard' : Fintype.card ι + Fintype.card κ = k ^ 2 + 1 := by rw [h2]; exact hcard
  have : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  have c2 : (Fintype.card κ : ℝ) = 2 := by exact_mod_cast h2
  have K2 : ∀ j, k * p j ≤ 1.4473 := by
    intro j; have sz := H.size hcard' j
    by_contra q; rw [not_le] at q; nlinarith
  have Kp : ∀ j, 0 < k * p j := fun j => mul_pos K0 (H.hp j)
  by_cases hall : ∀ j, 2 * (k * p j) * (c j * s j) ≤ c j + s j
  · have G : ∀ j, Good (k * p j * s j) (k * p j * c j) ((k * p j * s j) * (k * p j * c j) / 4) := fun j =>
      H.good hk j (by have := K2 j; have := Kp j; nlinarith) (hall j)
    have := H.assemble hk hcard' G (μ := 0.36) (β := 0.022) (C := 0.4) (by norm_num) (by rw [c2]; norm_num) (by rw [c2]; norm_num) (by
      intro u u1 u2; rw [c2]
      have f := mul_nonneg (sq_nonneg (u - 1.25)) (show 0 ≤ 0.19575 * u ^ 2 + 0.489375 * u - 0.083771875 by nlinarith)
      linarith)
    linarith
  · push Not at hall
    obtain ⟨j, hj⟩ := hall
    -- shrink to at most 1.414 / k
    have H' := H.shrink (p' := fun l => min (p l) (1.414 / k)) (fun l => lt_min (H.hp l) (by positivity)) (fun l => min_le_left _ _)
    have m0 := mul_pos (H.hc j) (H.hs j)
    have m1 := cs_half (H.unit j)
    have um : (c j + s j) ^ 2 = 1 + 2 * (c j * s j) := by linarith [H.unit j]
    have u1 := sum_ge_one (H.hc j).le (H.hs j).le (H.unit j)
    have big : 1.414 < k * p j := by
      by_contra q; rw [not_lt] at q
      have := half_small (Kp j) (by have := Kp j; nlinarith) u1 um m1 m0
      linarith
    have ks : (k:ℝ) * (1.414 / k) = 1.414 := by field_simp
    have pj : k * min (p j) (1.414 / k) = 1.414 := by
      rw [min_eq_right (by rw [div_le_iff₀ K0]; linarith), ks]
    have m2 : 0.48 < c j * s j := by
      by_contra q; rw [not_lt] at q
      have := mul_le_mul_of_nonneg_right (K2 j) m0.le
      nlinarith
    have G := H'.good hk j (by beta_reduce; rw [pj]; norm_num) (by beta_reduce; rw [pj]; exact half_small (by norm_num) (by norm_num) u1 um m1 m0)
    have W := H'.waste hk j G
    beta_reduce at W
    rw [pj, c2] at W
    have loss : ∑ l, k * p l - 0.0666 ≤ ∑ l, k * min (p l) (1.414 / k) := by
      have : ∑ l : κ, (k * p l - 0.0333) ≤ ∑ l, k * min (p l) (1.414 / k) := by
        refine sum_le_sum fun l _ => ?_
        rcases min_cases (p l) (1.414 / k) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
        · linarith
        · rw [ks]; linarith [K2 l]
      rw [sum_sub_distrib, sum_const, card_univ, h2] at this
      norm_num at this ⊢; linarith
    have sqs : ∑ l, (k * min (p l) (1.414 / k)) ^ 2 ≥ 2 * ∑ l, k * min (p l) (1.414 / k) - 2 + (1.414 - 1) ^ 2 := by
      have one := single_le_sum (f := fun l => (k * min (p l) (1.414 / k) - 1) ^ 2) (fun l _ => sq_nonneg _) (mem_univ j)
      beta_reduce at one; rw [pj] at one
      have e : ∑ l, (k * min (p l) (1.414 / k) - 1) ^ 2 = ∑ l, (k * min (p l) (1.414 / k)) ^ 2 - 2 * ∑ l, k * min (p l) (1.414 / k) + 2 := by
        have : (2:ℝ) = ∑ _l : κ, (1:ℝ) := by simp [c2]
        conv_rhs => arg 2; rw [this]
        rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun l _ => by ring
      linarith
    have hc' : (Fintype.card ι : ℝ) + 2 = k ^ 2 + 1 := by exact_mod_cast hcard
    have d1 : ∑ i, (k:ℝ) * d i = k * ∑ i, d i := by rw [mul_sum]
    have d2 : ∑ l, (k:ℝ) * p l = k * ∑ l, p l := by rw [mul_sum]
    rw [d1] at W; rw [d2] at loss
    norm_num at W sqs loss con
    linarith

#print axioms two_tilted
#print axioms three_tilted
#print axioms four_tilted
end F10
