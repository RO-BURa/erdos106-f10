/- Theorem 21: ten squares, exactly one tilted, with side at most 1/6: the total is at most 3. -/
import F10.SmallAt
set_option linter.unusedSimpArgs false
namespace F10
open Finset Tilt
variable {ι : Type} [Fintype ι]

theorem Uprights.load {x y d : ι → ℝ} (U : Uprights x y d) : Load x d := by
  intro t
  rw [load_on]
  have := disj_sum (on x d t) y d (fun i _ => U.pos i) 0 1 zero_le_one (fun i _ => ⟨U.y0 i, U.y1 i⟩) U.ysep
  linarith

theorem half_angle {c s : ℝ} (c0 : 0 < c) (s0 : 0 < s) (h1 : c ^ 2 + s ^ 2 = 1) (h : s ≤ c) :
    ∃ q : ℝ, 0 < q ∧ 70 * q ≤ 29 ∧ c * (1 + q ^ 2) = 1 - q ^ 2 ∧ s * (1 + q ^ 2) = 2 * q := by
  have n : (1 + c) ≠ 0 := by linarith
  refine ⟨s / (1 + c), by positivity, ?_, ?_, ?_⟩
  · rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    by_contra g
    have g1 : 29 < 41 * s := by linarith
    nlinarith
  · field_simp; linear_combination (c + 1) * h1
  · field_simp; linear_combination h1

theorem wall {p c s q z : ℝ} (hp : 0 < p) (hc : c * (1 + q ^ 2) = 1 - q ^ 2) (hs : s * (1 + q ^ 2) = 2 * q) (h : p * (c + s) / 2 ≤ p * z) :
    1 + 2 * q - q ^ 2 ≤ 2 * (1 + q ^ 2) * z := by
  have h' : (c + s) / 2 ≤ z := le_of_mul_le_mul_left (by linarith) hp
  have := mul_le_mul_of_nonneg_left h' (show 0 ≤ 2 * (1 + q ^ 2) by positivity)
  linarith

theorem no00 {c s : ℝ} (h : s ≤ c) : ¬ Bad c s 0 0 := by
  rintro ⟨X, Y, D, z₁, z₂, p, H, T⟩
  obtain ⟨q, q0, q1, hc, hs⟩ := half_angle H.c0 H.s0 H.unit h
  have E := eqs_vals (X := X) (Y := Y) (D := D) (z₁ := z₁) (z₂ := z₂) (r := 0) (k := 0) H.hp
  refine from_sum H.hp T (at00 q0 q1 (scaled H E) (wall H.hp hc hs (by have := H.p1; have := E.z1; push_cast at this; linarith)) (wall H.hp hc hs (by have := H.p3; have := E.z2; push_cast at this; linarith))
    (role_opt (g₁ := 0 / 3) (g₂ := 0 / 3) H.hp hc hs H.unit ((H.ro 0 0).2.2.2 rfl rfl) (by have := E.z1; push_cast at this; linarith) (by have := E.z2; push_cast at this; linarith) (by simp only [Bool.false_eq_true, ite_false, ite_true]; linarith [E.x00]) (by simp only [Bool.false_eq_true, ite_false, ite_true]; linarith [E.y00])))

theorem no01 {c s : ℝ} (h : s ≤ c) : ¬ Bad c s 0 1 := by
  rintro ⟨X, Y, D, z₁, z₂, p, H, T⟩
  obtain ⟨q, q0, q1, hc, hs⟩ := half_angle H.c0 H.s0 H.unit h
  have E := eqs_vals (X := X) (Y := Y) (D := D) (z₁ := z₁) (z₂ := z₂) (r := 0) (k := 1) H.hp
  refine from_sum H.hp T (at01 q0 q1 (scaled H E) (wall H.hp hc hs (by have := H.p3; have := E.z2; push_cast at this; linarith))
    (role_opt (g₁ := 1 / 3) (g₂ := 0 / 3) H.hp hc hs H.unit ((H.ro 0 0).2.2.1 rfl rfl) (by have := E.z1; push_cast at this; linarith) (by have := E.z2; push_cast at this; linarith) (by simp only [Bool.false_eq_true, ite_false, ite_true]; linarith [E.x00, E.d00]) (by simp only [Bool.false_eq_true, ite_false, ite_true]; linarith [E.y00]))
    (role_opt (g₁ := 1 / 3) (g₂ := 0 / 3) H.hp hc hs H.unit ((H.ro 0 1).2.2.2 rfl rfl) (by have := E.z1; push_cast at this; linarith) (by have := E.z2; push_cast at this; linarith) (by simp only [Bool.false_eq_true, ite_false, ite_true]; linarith [E.x01]) (by simp only [Bool.false_eq_true, ite_false, ite_true]; linarith [E.y01])))

theorem no02 {c s : ℝ} (h : s ≤ c) : ¬ Bad c s 0 2 := by
  rintro ⟨X, Y, D, z₁, z₂, p, H, T⟩
  obtain ⟨q, q0, q1, hc, hs⟩ := half_angle H.c0 H.s0 H.unit h
  have E := eqs_vals (X := X) (Y := Y) (D := D) (z₁ := z₁) (z₂ := z₂) (r := 0) (k := 2) H.hp
  refine from_sum H.hp T (at02 q0 q1 (scaled H E) (wall H.hp hc hs (by have := H.p3; have := E.z2; push_cast at this; linarith))
    (role_opt (g₁ := 2 / 3) (g₂ := 0 / 3) H.hp hc hs H.unit ((H.ro 0 1).2.2.1 rfl rfl) (by have := E.z1; push_cast at this; linarith) (by have := E.z2; push_cast at this; linarith) (by simp only [Bool.false_eq_true, ite_false, ite_true]; linarith [E.x01, E.d01]) (by simp only [Bool.false_eq_true, ite_false, ite_true]; linarith [E.y01]))
    (role_opt (g₁ := 2 / 3) (g₂ := 0 / 3) H.hp hc hs H.unit ((H.ro 0 2).2.2.2 rfl rfl) (by have := E.z1; push_cast at this; linarith) (by have := E.z2; push_cast at this; linarith) (by simp only [Bool.false_eq_true, ite_false, ite_true]; linarith [E.x02]) (by simp only [Bool.false_eq_true, ite_false, ite_true]; linarith [E.y02])))

theorem no11 {c s : ℝ} (h : s ≤ c) : ¬ Bad c s 1 1 := by
  rintro ⟨X, Y, D, z₁, z₂, p, H, T⟩
  obtain ⟨q, q0, q1, hc, hs⟩ := half_angle H.c0 H.s0 H.unit h
  have E := eqs_vals (X := X) (Y := Y) (D := D) (z₁ := z₁) (z₂ := z₂) (r := 1) (k := 1) H.hp
  refine from_sum H.hp T (at11 q0 q1 (scaled H E)
    (role_opt (g₁ := 1 / 3) (g₂ := 1 / 3) H.hp hc hs H.unit ((H.ro 0 0).1 rfl rfl) (by have := E.z1; push_cast at this; linarith) (by have := E.z2; push_cast at this; linarith) (by simp only [Bool.false_eq_true, ite_false, ite_true]; linarith [E.x00, E.d00]) (by simp only [Bool.false_eq_true, ite_false, ite_true]; linarith [E.y00, E.d00]))
    (role_opt (g₁ := 1 / 3) (g₂ := 1 / 3) H.hp hc hs H.unit ((H.ro 0 1).2.1 rfl rfl) (by have := E.z1; push_cast at this; linarith) (by have := E.z2; push_cast at this; linarith) (by simp only [Bool.false_eq_true, ite_false, ite_true]; linarith [E.x01]) (by simp only [Bool.false_eq_true, ite_false, ite_true]; linarith [E.y01, E.d01]))
    (role_opt (g₁ := 1 / 3) (g₂ := 1 / 3) H.hp hc hs H.unit ((H.ro 1 0).2.2.1 rfl rfl) (by have := E.z1; push_cast at this; linarith) (by have := E.z2; push_cast at this; linarith) (by simp only [Bool.false_eq_true, ite_false, ite_true]; linarith [E.x10, E.d10]) (by simp only [Bool.false_eq_true, ite_false, ite_true]; linarith [E.y10]))
    (role_opt (g₁ := 1 / 3) (g₂ := 1 / 3) H.hp hc hs H.unit ((H.ro 1 1).2.2.2 rfl rfl) (by have := E.z1; push_cast at this; linarith) (by have := E.z2; push_cast at this; linarith) (by simp only [Bool.false_eq_true, ite_false, ite_true]; linarith [E.x11]) (by simp only [Bool.false_eq_true, ite_false, ite_true]; linarith [E.y11])))

theorem no_bad {c s : ℝ} {r k : ℕ} (hr : r ≤ 3) (hk : k ≤ 3) : ¬ Bad c s r k := by
  have main : ∀ {c s : ℝ}, s ≤ c → ∀ r ≤ 3, ∀ k ≤ 3, ¬ Bad c s r k := by
    intro c s h r hr k hk B
    have B1 := B.rot hr
    have B2 := B1.rot hk
    have B3 := B2.rot (show 3 - r ≤ 3 by omega)
    interval_cases r <;> interval_cases k <;>
      first
        | exact no00 h B | exact no01 h B | exact no02 h B | exact no11 h B
        | exact no00 h B1 | exact no01 h B1 | exact no02 h B1 | exact no11 h B1
        | exact no00 h B2 | exact no01 h B2 | exact no02 h B2 | exact no11 h B2
        | exact no00 h B3 | exact no01 h B3 | exact no02 h B3 | exact no11 h B3
  intro B
  rcases le_total s c with h | h
  · exact main h r hr k hk B
  · exact main h k hk r hr B.swap

/-- **Theorem 21.** One tilted square P with side p ≤ 1/6 and nine upright squares: the total side is at most 3. -/
theorem one_small_tilted {x y d : ι → ℝ} {x₀ y₀ p c s : ℝ} (H : OneTilted x y d x₀ y₀ p c s) (hc : Fintype.card ι = 9) (h6 : p ≤ 1 / 6) :
    p + ∑ i, d i ≤ 3 := by
  classical
  by_contra T
  rw [not_le] at T
  have U := H.uprights
  obtain ⟨e, ro, co, up, dn, oy, ox⟩ := pattern hc U (by linarith)
  have St : ∑ i, d i = Tot (fun i j => d (e (i, j))) := by
    rw [← e.sum_comp, Fintype.sum_prod_type]; unfold Tot; simp only [Fin.sum_univ_three]
  have big : ∀ m, p < d m := by
    intro m
    have := eight U.pos U.x0 U.x1 U.load (univ.erase m) (by rw [card_erase_of_mem (mem_univ _), card_univ, hc])
    have := add_sum_erase univ d (mem_univ m)
    linarith
  have r1 := fun i => ro i 0 1 (by decide)
  have r2 := fun i => ro i 1 2 (by decide)
  have c1 := fun j => co 0 1 j (by decide)
  have c2 := fun j => co 1 2 j (by decide)
  have a0 := fun i => U.x0 (e (i, 0))
  have a1 := fun i => U.x1 (e (i, 2))
  have b0 := fun j => U.y0 (e (0, j))
  have b1 := fun j => U.y1 (e (2, j))
  rw [St] at T
  have T' := T
  unfold Tot at T'
  simp only at T' r1 r2 c1 c2 a0 a1 b0 b1
  have B := bounds H.hp H.unit H.hc.le H.hs.le H.insideP
  obtain ⟨r, hr, k, hk, R⟩ := crossing (X := fun i j => x (e (i, j)) - d (e (i, j)) / 2) (Y := fun i j => y (e (i, j)) - d (e (i, j)) / 2) (D := fun i j => d (e (i, j)))
    H.hp H.hc H.hs H.unit (fun i j => H.enters (e (i, j))) (fun i j => big _) ro co oy ox
    (fun i => by
      have r10 := r1 0; have r11 := r1 1; have r12 := r1 2; have r20 := r2 0; have r21 := r2 1; have r22 := r2 2
      have a00 := a0 0; have a01 := a0 1; have a02 := a0 2; have a10 := a1 0; have a11 := a1 1; have a12 := a1 2
      fin_cases i <;> constructor <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith)
    (fun j => by
      have r10 := c1 0; have r11 := c1 1; have r12 := c1 2; have r20 := c2 0; have r21 := c2 1; have r22 := c2 2
      have a00 := b0 0; have a01 := b0 1; have a02 := b0 2; have a10 := b1 0; have a11 := b1 1; have a12 := b1 2
      fin_cases j <;> constructor <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith)
  exact no_bad hr hk ⟨_, _, _, x₀, y₀, p, ⟨H.hp, H.hc, H.hs, H.unit, a0, a1, b0, b1, fun i => ⟨r1 i, r2 i⟩, fun j => ⟨c1 j, c2 j⟩, up, dn,
    by linarith [B.1], by linarith [B.2.1], by linarith [B.2.2.1], by linarith [B.2.2.2], R⟩, T⟩

#print axioms one_small_tilted
end F10
