/- Lemma 15: the gains of upright squares at one corner of the box. All lengths are in units of 1/k. The corner triangle has legs a (on x) and b (on y).
A square of side D has its far vertex at (r, g), measured from the corner. -/
import F10.StandIn
namespace F10
open Finset
variable {ι : Type}

/-- covered area minus (D - 1)² -/
noncomputable def gain (r g D : ℝ) : ℝ := min r D * min g D - (D - 1) ^ 2

/-- the largest gain of one square above the height z -/
noncomputable def phi (a b z : ℝ) : ℝ := (a * (b - z) / b + 2) ^ 2 * b / (4 * (a + b)) - 1

/-- what is needed so that two squares on top of each other gain no more than one -/
def Two (a b : ℝ) : Prop := b * (8 * b + 4 * a + 2 * a * b + a ^ 2) ≤ 16 * b + 12 * a

theorem stack_step {a b z g D : ℝ} (a0 : 0 < a) (b0 : 0 < b) (h2 : Two a b) (z0 : 0 ≤ z) (D0 : 0 < D) (hz : z ≤ g - D) (hg : g ≤ b) :
    a * (b - g) / b * D - (D - 1) ^ 2 + max 0 (phi a b g) ≤ max 0 (phi a b z) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = a / b := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; positivity
  have ρb : ρ * b = a := by rw [hρ]; field_simp
  have form : ∀ t, a * (b - t) / b = a - ρ * t := by intro t; rw [hρ]; field_simp
  have form2 : ∀ t, phi a b t = (a - ρ * t + 2) ^ 2 / (4 * (1 + ρ)) - 1 := by
    intro t; unfold phi; rw [form]
    have : 4 * (a + b) = 4 * (1 + ρ) * b := by rw [← ρb]; ring
    rw [this]; field_simp
  have c0 : 0 < 4 * (1 + ρ) := by linarith
  obtain ⟨α, hα⟩ : ∃ α, α = a - ρ * z := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = a - ρ * g := ⟨_, rfl⟩
  have β0 : 0 ≤ β := by have := mul_le_mul_of_nonneg_left hg ρ0.le; linarith
  have αβ : β ≤ α - ρ * D := by have := mul_le_mul_of_nonneg_left hz ρ0.le; linarith
  have αa : α ≤ a := by have := mul_nonneg ρ0.le z0; linarith
  have one : ∀ e, β * D - (D - 1) ^ 2 + e / (4 * (1 + ρ)) ≤ (α + 2) ^ 2 / (4 * (1 + ρ)) - 1 ↔ (4 * (1 + ρ)) * (β * D - (D - 1) ^ 2 + 1) + e ≤ (α + 2) ^ 2 := by
    intro e
    rw [le_sub_iff_add_le, le_div_iff₀ c0]
    have : (β * D - (D - 1) ^ 2 + e / (4 * (1 + ρ)) + 1) * (4 * (1 + ρ)) = (4 * (1 + ρ)) * (β * D - (D - 1) ^ 2 + 1) + e := by field_simp; ring
    rw [this]
  have βD := mul_le_mul_of_nonneg_right αβ D0.le
  rw [form2 g, form2 z, form g, ← hα, ← hβ]
  refine le_max_of_le_right ?_
  rcases le_total ((β + 2) ^ 2 / (4 * (1 + ρ)) - 1) 0 with h | h
  · rw [max_eq_left h]
    have := (one 0).2 (by
      have q := mul_le_mul_of_nonneg_left βD c0.le
      nlinarith [sq_nonneg (α + 2 - 2 * (1 + ρ) * D)])
    rw [zero_div] at this; exact this
  · rw [max_eq_right h]
    have := (one ((β + 2) ^ 2 - 4 * (1 + ρ))).2 (by
      have q := mul_le_mul_of_nonneg_left βD c0.le
      have m : (β + 2) ^ 2 ≤ (α - ρ * D + 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      -- the discriminant
      have A : (α + 2) ^ 2 * (2 + ρ) ≤ 4 * (1 + ρ) * (2 + 3 * ρ) := by
        have m2 : (α + 2) ^ 2 ≤ (a + 2) ^ 2 := pow_le_pow_left₀ (by have := mul_pos ρ0 D0; linarith) (by linarith) 2
        have m3 := mul_le_mul_of_nonneg_right m2 (show 0 ≤ 2 + ρ by linarith)
        have h2' : 8 * b + 4 * a + 2 * a * b + a ^ 2 ≤ 16 + 12 * ρ := by
          have : b * (8 * b + 4 * a + 2 * a * b + a ^ 2) ≤ b * (16 + 12 * ρ) := by unfold Two at h2; linarith
          exact le_of_mul_le_mul_left this b0
        have := mul_le_mul_of_nonneg_left h2' ρ0.le
        have e : (a + 2) ^ 2 * (2 + ρ) = 8 + 4 * ρ + ρ * (8 * b + 4 * a + 2 * a * b + a ^ 2) := by rw [← ρb]; ring
        rw [e] at m3; linarith
      have F : 0 ≤ (2 + ρ) * (2 + 3 * ρ) * D ^ 2 - 2 * (2 + ρ) * (α + 2) * D + 4 * (1 + ρ) := by
        have t : 0 < 2 + 3 * ρ := by linarith
        refine le_of_mul_le_mul_left ?_ t
        have := mul_nonneg (show 0 ≤ 2 + ρ by linarith) (sq_nonneg ((2 + 3 * ρ) * D - (α + 2)))
        linarith
      nlinarith)
    rw [sub_div, div_self c0.ne'] at this; exact this

/-- squares on top of each other, all above the height z -/
theorem stack {a b : ℝ} (a0 : 0 < a) (b0 : 0 < b) (h2 : Two a b) (S : Finset ι) (r g D : ι → ℝ) :
    ∀ z, 0 ≤ z → (∀ i ∈ S, 0 < D i ∧ 0 < r i ∧ r i * b + g i * a ≤ a * b ∧ z ≤ g i - D i) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → g i ≤ g j - D j ∨ g j ≤ g i - D i) → ∑ i ∈ S, gain (r i) (g i) (D i) ≤ max 0 (phi a b z) := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    intro z z0 h hs
    rcases S.eq_empty_or_nonempty with e | e
    · subst e; simp
    obtain ⟨m, hm, hmin⟩ := S.exists_min_image g e
    obtain ⟨D0, r0, tri, zD⟩ := h m hm
    have gb : g m ≤ b := by
      have := mul_pos r0 b0; exact le_of_mul_le_mul_right (show g m * a ≤ b * a by linarith) a0
    have I := ih (S.erase m) (erase_ssubset hm) (g m) (by linarith) (fun i hi => by
        have hi' := mem_of_mem_erase hi
        obtain ⟨p1, p2, p3, _⟩ := h i hi'
        refine ⟨p1, p2, p3, ?_⟩
        rcases hs i hi' m hm (ne_of_mem_erase hi) with q | q
        · have := hmin i hi'; linarith
        · exact q) (fun i hi j hj => hs i (mem_of_mem_erase hi) j (mem_of_mem_erase hj))
    rw [← add_sum_erase S _ hm]
    have st := stack_step a0 b0 h2 z0 D0 zD gb
    have gm : gain (r m) (g m) (D m) ≤ a * (b - g m) / b * D m - (D m - 1) ^ 2 := by
      unfold gain
      have q1 : r m ≤ a * (b - g m) / b := by rw [le_div_iff₀ b0]; linarith
      have q2 : min (r m) (D m) * min (g m) (D m) ≤ r m * D m :=
        mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min (by linarith) D0.le) r0.le
      have := mul_le_mul_of_nonneg_right q1 D0.le
      linarith
    linarith

/-- the conditions on the triangle and on the claimed bound Γ -/
structure Good (a b Γ : ℝ) : Prop where
  a0 : 0 < a
  b0 : 0 < b
  prod : a * b ≤ 2
  half : 2 * (a * b) ≤ a + b
  two : Two a b
  two' : Two b a
  G : a * b / 4 ≤ Γ
  ex : a * (8 * b + a * b - 12) ≤ 4 * (3 * a + 4 * b) * (Γ - a * b / 4)
  ex' : b * (8 * a + b * a - 12) ≤ 4 * (3 * b + 4 * a) * (Γ - a * b / 4)

theorem Good.symm {a b Γ : ℝ} (h : Good a b Γ) : Good b a Γ :=
  ⟨h.b0, h.a0, by linarith [h.prod], by linarith [h.half], h.two', h.two, by linarith [h.G], by have := h.ex'; rw [mul_comm a b] at this; exact this, by have := h.ex; rw [mul_comm a b] at this; rw [mul_comm a b]; exact this⟩

theorem only_phi {a b Γ : ℝ} (h : Good a b Γ) {r g : ℝ} (g0 : 0 ≤ g) (t : r * b + g * a ≤ a * b) : r * g + phi a b g ≤ Γ := by
  have a0 := h.a0; have b0 := h.b0
  obtain ⟨w, hw⟩ : ∃ w, w = (b - g) / b := ⟨_, rfl⟩
  have e1 : g = b * (1 - w) := by rw [hw]; field_simp; ring
  have e2 : a * (b - g) / b = a * w := by rw [hw]; field_simp
  have r1 : r ≤ a * w := by rw [← e2, le_div_iff₀ b0]; linarith
  have r2 := mul_le_mul_of_nonneg_right r1 g0
  unfold phi; rw [e2]
  suffices q : (a * w + 2) ^ 2 * b ≤ (Γ - a * w * g + 1) * (4 * (a + b)) by
    have := (div_le_iff₀ (show 0 < 4 * (a + b) by linarith)).2 q; linarith
  rw [e1]
  have T : 0 < 3 * a + 4 * b := by linarith
  refine le_of_mul_le_mul_left ?_ T
  have s := mul_nonneg (mul_pos a0 b0).le (sq_nonneg ((3 * a + 4 * b) * w - 2 * (a + b + 1)))
  have x := mul_le_mul_of_nonneg_left h.ex (show 0 ≤ a + b by linarith)
  linarith

theorem both {a b Γ : ℝ} (h : Good a b Γ) {r g : ℝ} (r0 : 0 ≤ r) (g0 : 0 ≤ g) (t : r * b + g * a ≤ a * b) : r * g + phi a b g + phi b a r ≤ Γ := by
  have a0 := h.a0; have b0 := h.b0
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = g / b := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = r / a := ⟨_, rfl⟩
  have σ0 : 0 ≤ σ := by rw [hσ]; positivity
  have τ0 : 0 ≤ τ := by rw [hτ]; positivity
  have e1 : g = b * σ := by rw [hσ]; field_simp
  have e2 : r = a * τ := by rw [hτ]; field_simp
  have ab := mul_pos a0 b0
  have st : σ + τ ≤ 1 := by
    rw [e1, e2] at t; exact le_of_mul_le_mul_left (show (a * b) * (σ + τ) ≤ (a * b) * 1 by linarith) ab
  have f1 : a * (b - g) / b = a * (1 - σ) := by rw [e1]; field_simp
  have f2 : b * (a - r) / a = b * (1 - τ) := by rw [e2]; field_simp
  unfold phi; rw [f1, f2, e1, e2, add_comm b a]
  have s0 : 0 < 4 * (a + b) := by linarith
  suffices q : (a * (1 - σ) + 2) ^ 2 * b + (b * (1 - τ) + 2) ^ 2 * a ≤ (Γ + 2 - a * τ * (b * σ)) * (4 * (a + b)) by
    have := (div_le_iff₀ s0).2 q; rw [add_div] at this; linarith
  have G := mul_le_mul_of_nonneg_right h.G s0.le
  -- products
  have p1 : (1 - σ) ^ 2 ≤ 1 := by nlinarith
  have p2 : (1 - τ) ^ 2 ≤ 1 := by nlinarith
  have q1 := mul_le_mul_of_nonneg_left p1 (mul_pos ab a0).le
  have q2 := mul_le_mul_of_nonneg_left p2 (mul_pos ab b0).le
  have q3 := mul_le_mul_of_nonneg_left h.half (show 0 ≤ 2 - σ - τ by linarith)
  have q4 : (a * b) * (σ * τ) ≤ 2 * (σ * τ) := mul_le_mul_of_nonneg_right h.prod (mul_nonneg σ0 τ0)
  have q5 : 2 * (σ * τ) ≤ (σ + τ) / 2 := by nlinarith [sq_nonneg (σ - τ), mul_nonneg (add_nonneg σ0 τ0) (sub_nonneg.2 st)]
  have q6 := mul_le_mul_of_nonneg_right (q4.trans q5) s0.le
  linarith

theorem prod_le {a b Γ : ℝ} (h : Good a b Γ) {r g : ℝ} (r0 : 0 ≤ r) (g0 : 0 ≤ g) (t : r * b + g * a ≤ a * b) : r * g ≤ Γ := by
  have ab := mul_pos h.a0 h.b0
  refine le_trans ?_ h.G
  refine le_of_mul_le_mul_left ?_ ab
  have u0 : 0 ≤ r * b + g * a := add_nonneg (mul_nonneg r0 h.b0.le) (mul_nonneg g0 h.a0.le)
  have := mul_le_mul t t u0 ab.le
  linarith [sq_nonneg (r * b - g * a)]

/-- the maximum over the position of the square at the corner -/
theorem total {a b Γ : ℝ} (h : Good a b Γ) {r g : ℝ} (r0 : 0 ≤ r) (g0 : 0 ≤ g) (t : r * b + g * a ≤ a * b) :
    r * g + max 0 (phi a b g) + max 0 (phi b a r) ≤ Γ := by
  have t' : g * a + r * b ≤ b * a := by linarith
  rcases max_cases 0 (phi a b g) with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases max_cases 0 (phi b a r) with ⟨e2, _⟩ | ⟨e2, _⟩ <;> rw [e1, e2]
  · have := prod_le h r0 g0 t; linarith
  · have := only_phi h.symm r0 t'; linarith
  · have := only_phi h g0 t; linarith
  · exact both h r0 g0 t

/-- **Lemma 15.** The gains at one corner add up to at most Γ. -/
theorem corner_gain {a b Γ : ℝ} (h : Good a b Γ) (S : Finset ι) (r g D : ι → ℝ)
    (hS : ∀ i ∈ S, 0 < D i ∧ 0 < r i ∧ 0 < g i ∧ r i * b + g i * a ≤ a * b ∧ 0 < gain (r i) (g i) (D i))
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (r i ≤ r j - D j ∨ r j ≤ r i - D i) ∨ (g i ≤ g j - D j ∨ g j ≤ g i - D i)) :
    ∑ i ∈ S, gain (r i) (g i) (D i) ≤ Γ := by
  classical
  have a0 := h.a0; have b0 := h.b0
  -- no square lies inside the triangle
  have notin : ∀ i ∈ S, ¬ (D i ≤ r i ∧ D i ≤ g i) := by
    rintro i hi ⟨h1, h2⟩
    obtain ⟨D0, _, _, tri, G⟩ := hS i hi
    unfold gain at G; rw [min_eq_right h1, min_eq_right h2] at G
    have q1 := mul_le_mul_of_nonneg_right h1 b0.le
    have q2 := mul_le_mul_of_nonneg_right h2 a0.le
    have q3 : (a + b) * (2 * D i) ≤ (a + b) * 1 := by linarith [h.half]
    have := le_of_mul_le_mul_left q3 (add_pos a0 b0)
    nlinarith
  obtain ⟨U, hU⟩ : ∃ U, U = S.filter fun i => r i < D i ∧ D i ≤ g i := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = S.filter fun i => D i ≤ r i ∧ g i < D i := ⟨_, rfl⟩
  obtain ⟨O, hO⟩ : ∃ O, O = S.filter fun i => r i < D i ∧ g i < D i := ⟨_, rfl⟩
  have split : ∑ i ∈ S, gain (r i) (g i) (D i) = ∑ i ∈ O, gain (r i) (g i) (D i) + ∑ i ∈ U, gain (r i) (g i) (D i) + ∑ i ∈ R, gain (r i) (g i) (D i) := by
    rw [hU, hR, hO, sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have := notin i hi
    rcases lt_or_ge (r i) (D i) with c1 | c1 <;> rcases lt_or_ge (g i) (D i) with c2 | c2
    · simp [c1, c2, not_le.2 c1, not_le.2 c2]
    · simp [c1, c2, not_le.2 c1, not_lt.2 c2]
    · simp [c1, c2, not_lt.2 c1, not_le.2 c2]
    · exact absurd ⟨c1, c2⟩ this
  -- the two stacks above (0, z) and (z', 0)
  have up : ∀ z, 0 ≤ z → (∀ i ∈ U, z ≤ g i - D i) → ∑ i ∈ U, gain (r i) (g i) (D i) ≤ max 0 (phi a b z) := by
    intro z z0 hz
    refine stack a0 b0 h.two U r g D z z0 (fun i hi => ?_) (fun i hi j hj hij => ?_)
    · have hi' := hi; rw [hU, mem_filter] at hi'; have q := hS i hi'.1; exact ⟨q.1, q.2.1, q.2.2.2.1, hz i hi⟩
    · rw [hU, mem_filter] at hi hj
      rcases hs i hi.1 j hj.1 hij with (q | q) | q
      · linarith [(hS i hi.1).2.1, hj.2.1]
      · linarith [(hS j hj.1).2.1, hi.2.1]
      · exact q
  have ri : ∀ z, 0 ≤ z → (∀ i ∈ R, z ≤ r i - D i) → ∑ i ∈ R, gain (r i) (g i) (D i) ≤ max 0 (phi b a z) := by
    intro z z0 hz
    have e : ∑ i ∈ R, gain (r i) (g i) (D i) = ∑ i ∈ R, gain (g i) (r i) (D i) := sum_congr rfl fun i _ => by unfold gain; ring
    rw [e]
    refine stack b0 a0 h.two' R g r D z z0 (fun i hi => ?_) (fun i hi j hj hij => ?_)
    · have hi' := hi; rw [hR, mem_filter] at hi'; have q := hS i hi'.1; exact ⟨q.1, q.2.2.1, by linarith [q.2.2.2.1], hz i hi⟩
    · rw [hR, mem_filter] at hi hj
      rcases hs i hi.1 j hj.1 hij with q | (q | q)
      · exact q
      · linarith [(hS i hi.1).2.2.1, hj.2.2]
      · linarith [(hS j hj.1).2.2.1, hi.2.2]
  rw [split]
  rcases O.eq_empty_or_nonempty with e | ⟨m, hm⟩
  · rw [e, sum_empty]
    have u := up 0 le_rfl (fun i hi => by rw [hU, mem_filter] at hi; linarith [hi.2.2])
    have v := ri 0 le_rfl (fun i hi => by rw [hR, mem_filter] at hi; linarith [hi.2.1])
    have := total h le_rfl le_rfl (by linarith [mul_pos a0 b0])
    linarith
  · have hm' := hm; rw [hO, mem_filter] at hm'
    obtain ⟨mS, m1, m2⟩ := hm'
    obtain ⟨D0, r0, g0, tri, _⟩ := hS m mS
    have one : O = {m} := by
      refine eq_singleton_iff_unique_mem.2 ⟨hm, fun i hi => ?_⟩
      rw [hO, mem_filter] at hi
      by_contra ne
      have q := hS i hi.1
      rcases hs i hi.1 m mS ne with (w | w) | (w | w)
      · linarith [q.2.1]
      · linarith [hi.2.1]
      · linarith [q.2.2.1]
      · linarith [hi.2.2]
    rw [one, sum_singleton]
    have gm : gain (r m) (g m) (D m) ≤ r m * g m := by
      unfold gain; rw [min_eq_left m1.le, min_eq_left m2.le]; linarith [sq_nonneg (D m - 1)]
    have u := up (g m) g0.le (fun i hi => by
      rw [hU, mem_filter] at hi
      have q := hS i hi.1
      rcases hs i hi.1 m mS (by rintro rfl; linarith [hi.2.2]) with (w | w) | (w | w)
      · linarith [q.2.1]
      · linarith [hi.2.1]
      · linarith [q.2.2.1]
      · exact w)
    have v := ri (r m) r0.le (fun i hi => by
      rw [hR, mem_filter] at hi
      have q := hS i hi.1
      rcases hs i hi.1 m mS (by rintro rfl; linarith [hi.2.1]) with (w | w) | (w | w)
      · linarith [q.2.1]
      · exact w
      · linarith [q.2.2.1]
      · linarith [hi.2.2])
    have := total h r0.le g0.le tri
    linarith
end F10
