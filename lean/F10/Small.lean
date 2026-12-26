/- Theorem 21: ten squares, one tilted with side at most 1/6. Symmetries and the assembly. -/
import F10.Tilt.S00
import F10.Tilt.S01
import F10.Tilt.S02
import F10.Tilt.M20
namespace F10
open Finset

/-- a 3 × 3 table of upright squares and P with centre (z₁, z₂) at the crossing (r, k) -/
structure Conf (X Y D : Fin 3 → Fin 3 → ℝ) (z₁ z₂ p c s : ℝ) (r k : ℕ) : Prop where
  hp : 0 < p
  c0 : 0 < c
  s0 : 0 < s
  unit : c ^ 2 + s ^ 2 = 1
  xl : ∀ i, 0 ≤ X i 0
  xr : ∀ i, X i 2 + D i 2 ≤ 1
  yl : ∀ j, 0 ≤ Y 0 j
  yt : ∀ j, Y 2 j + D 2 j ≤ 1
  row : ∀ i, X i 0 + D i 0 ≤ X i 1 ∧ X i 1 + D i 1 ≤ X i 2
  col : ∀ j, Y 0 j + D 0 j ≤ Y 1 j ∧ Y 1 j + D 1 j ≤ Y 2 j
  up : ∀ i i' j j', i < i' → j < j' → X i j + D i j ≤ X i' j' ∨ Y i j + D i j ≤ Y i' j'
  dn : ∀ i i' j j', i < i' → j < j' → X i' j + D i' j ≤ X i j' ∨ Y i j' + D i j' ≤ Y i' j
  p1 : p * (c + s) / 2 ≤ z₁
  p2 : z₁ ≤ 1 - p * (c + s) / 2
  p3 : p * (c + s) / 2 ≤ z₂
  p4 : z₂ ≤ 1 - p * (c + s) / 2
  ro : ∀ i j : Fin 3,
      (i.1 + 1 = r → j.1 + 1 = k → Role false false (X i j) (Y i j) (D i j) (z₁ - p * (c + s) / 2) (z₂ - p * (c + s) / 2) p c s) ∧
      (i.1 + 1 = r → j.1 = k → Role true false (X i j) (Y i j) (D i j) (z₁ - p * (c + s) / 2) (z₂ - p * (c + s) / 2) p c s) ∧
      (i.1 = r → j.1 + 1 = k → Role false true (X i j) (Y i j) (D i j) (z₁ - p * (c + s) / 2) (z₂ - p * (c + s) / 2) p c s) ∧
      (i.1 = r → j.1 = k → Role true true (X i j) (Y i j) (D i j) (z₁ - p * (c + s) / 2) (z₂ - p * (c + s) / 2) p c s)

def Tot (D : Fin 3 → Fin 3 → ℝ) : ℝ := (D 0 0 + D 0 1 + D 0 2) + (D 1 0 + D 1 1 + D 1 2) + (D 2 0 + D 2 1 + D 2 2)

/-- a counterexample at the crossing (r, k) -/
def Bad (c s : ℝ) (r k : ℕ) : Prop := ∃ X Y D z₁ z₂ p, Conf X Y D z₁ z₂ p c s r k ∧ 3 < p + Tot D

theorem role_swap {fx fy : Bool} {X Y D z₁ z₂ p c s : ℝ} (h : Role fx fy X Y D (z₁ - p * (c + s) / 2) (z₂ - p * (c + s) / 2) p c s) :
    Role fy fx Y X D (z₂ - p * (s + c) / 2) (z₁ - p * (s + c) / 2) p s c := by
  unfold Role At depth at *
  rcases h with h | h | h
  · right; left; cases fx <;> simp at h ⊢ <;> linarith
  · left; cases fy <;> simp at h ⊢ <;> linarith
  · right; right; cases fx <;> cases fy <;> simp at h ⊢ <;> linarith

theorem role_flip {fx fy : Bool} {X Y D z₁ z₂ p c s : ℝ} (h : Role fx fy X Y D (z₁ - p * (c + s) / 2) (z₂ - p * (c + s) / 2) p c s) :
    Role (!fx) fy (1 - X - D) Y D (1 - z₁ - p * (s + c) / 2) (z₂ - p * (s + c) / 2) p s c := by
  unfold Role At depth at *
  rcases h with h | h | h
  · left; cases fx <;> simp at h ⊢ <;> linarith
  · right; left; cases fy <;> simp at h ⊢ <;> linarith
  · right; right; cases fx <;> cases fy <;> simp at h ⊢ <;> linarith

theorem Bad.swap {c s : ℝ} {r k : ℕ} (h : Bad c s r k) : Bad s c k r := by
  obtain ⟨X, Y, D, z₁, z₂, p, H, T⟩ := h
  refine ⟨fun i j => Y j i, fun i j => X j i, fun i j => D j i, z₂, z₁, p, ⟨H.hp, H.s0, H.c0, by linarith [H.unit], H.yl, H.yt, H.xl, H.xr, H.col, H.row,
    fun i i' j j' h h' => (H.up j j' i i' h' h).symm, fun i i' j j' h h' => (H.dn j j' i i' h' h).symm, by linarith [H.p3], by linarith [H.p4], by linarith [H.p1], by linarith [H.p2],
    fun i j => ⟨fun a b => role_swap ((H.ro j i).1 b a), fun a b => role_swap ((H.ro j i).2.2.1 b a), fun a b => role_swap ((H.ro j i).2.1 b a), fun a b => role_swap ((H.ro j i).2.2.2 b a)⟩⟩, ?_⟩
  unfold Tot at *; linarith

theorem Bad.flip {c s : ℝ} {r k : ℕ} (hk : k ≤ 3) (h : Bad c s r k) : Bad s c r (3 - k) := by
  obtain ⟨X, Y, D, z₁, z₂, p, H, T⟩ := h
  have rv : ∀ j : Fin 3, (Fin.rev j).1 = 2 - j.1 := fun j => by simp only [Fin.val_rev]; omega
  have rl : ∀ j j' : Fin 3, j < j' → Fin.rev j' < Fin.rev j := fun j j' h => Fin.rev_lt_rev.2 h
  refine ⟨fun i j => 1 - X i (Fin.rev j) - D i (Fin.rev j), fun i j => Y i (Fin.rev j), fun i j => D i (Fin.rev j), 1 - z₁, z₂, p,
    ⟨H.hp, H.s0, H.c0, by linarith [H.unit], fun i => ?_, fun i => ?_, fun j => H.yl _, fun j => H.yt _, fun i => ?_, fun j => H.col _,
    fun i i' j j' h h' => ?_, fun i i' j j' h h' => ?_, by linarith [H.p2], by linarith [H.p1], by linarith [H.p3], by linarith [H.p4],
    fun i j => ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_⟩⟩, ?_⟩
  · have := H.xr i; show 0 ≤ 1 - X i 2 - D i 2; linarith
  · have := H.xl i; show 1 - X i 0 - D i 0 + D i 0 ≤ 1; linarith
  · have := H.row i
    constructor
    · show 1 - X i 2 - D i 2 + D i 2 ≤ 1 - X i 1 - D i 1; linarith
    · show 1 - X i 1 - D i 1 + D i 1 ≤ 1 - X i 0 - D i 0; linarith
  · rcases H.dn i i' _ _ h (rl _ _ h') with q | q
    · left; linarith
    · right; exact q
  · rcases H.up i i' _ _ h (rl _ _ h') with q | q
    · left; linarith
    · right; exact q
  · have := j.2; exact role_flip ((H.ro i (Fin.rev j)).2.1 a (by rw [rv]; omega))
  · have := j.2; exact role_flip ((H.ro i (Fin.rev j)).1 a (by rw [rv]; omega))
  · have := j.2; exact role_flip ((H.ro i (Fin.rev j)).2.2.2 a (by rw [rv]; omega))
  · have := j.2; exact role_flip ((H.ro i (Fin.rev j)).2.2.1 a (by rw [rv]; omega))
  · unfold Tot at *
    show 3 < p + ((D 0 2 + D 0 1 + D 0 0) + (D 1 2 + D 1 1 + D 1 0) + (D 2 2 + D 2 1 + D 2 0)); linarith

theorem Bad.rot {c s : ℝ} {r k : ℕ} (hr : r ≤ 3) (h : Bad c s r k) : Bad c s k (3 - r) := h.swap.flip hr

/-! The linear problem -/

/-- the unknowns: sizes, left sides, bottoms, centre of P, all measured from the grid in units of p -/
noncomputable def vals (X Y D : Fin 3 → Fin 3 → ℝ) (z₁ z₂ p : ℝ) (r k : ℕ) : ℕ → ℝ
  | 0 => (D 0 0 - 1/3) / p | 1 => (D 0 1 - 1/3) / p | 2 => (D 0 2 - 1/3) / p
  | 3 => (D 1 0 - 1/3) / p | 4 => (D 1 1 - 1/3) / p | 5 => (D 1 2 - 1/3) / p
  | 6 => (D 2 0 - 1/3) / p | 7 => (D 2 1 - 1/3) / p | 8 => (D 2 2 - 1/3) / p
  | 9 => X 0 0 / p | 10 => (X 0 1 - 1/3) / p | 11 => (X 0 2 - 2/3) / p
  | 12 => X 1 0 / p | 13 => (X 1 1 - 1/3) / p | 14 => (X 1 2 - 2/3) / p
  | 15 => X 2 0 / p | 16 => (X 2 1 - 1/3) / p | 17 => (X 2 2 - 2/3) / p
  | 18 => Y 0 0 / p | 19 => Y 0 1 / p | 20 => Y 0 2 / p
  | 21 => (Y 1 0 - 1/3) / p | 22 => (Y 1 1 - 1/3) / p | 23 => (Y 1 2 - 1/3) / p
  | 24 => (Y 2 0 - 2/3) / p | 25 => (Y 2 1 - 2/3) / p | 26 => (Y 2 2 - 2/3) / p
  | 27 => (z₁ - k / 3) / p | 28 => (z₂ - r / 3) / p
  | _ => 0

open Tilt in
theorem from_sum {X Y D : Fin 3 → Fin 3 → ℝ} {z₁ z₂ p : ℝ} {r k : ℕ} (hp : 0 < p) (T : 3 < p + Tot D)
    (h : ∑ i ∈ range 9, vals X Y D z₁ z₂ p r k i ≤ -1) : False := by
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, vals] at h
  simp only [← add_div] at h
  rw [div_le_iff₀ hp] at h
  unfold Tot at T; linarith

/-- the three options of a role, in the variables of the linear problem; a, b: the tip of the square, q = tan(t/2) -/
def Opt (fx fy : Bool) (a b px py q : ℝ) : Prop :=
  (if fx then 2 * (1 + q ^ 2) * px + (1 + 2 * q - q ^ 2) ≤ 2 * (1 + q ^ 2) * a else 2 * (1 + q ^ 2) * a + (1 + 2 * q - q ^ 2) ≤ 2 * (1 + q ^ 2) * px) ∨
  (if fy then 2 * (1 + q ^ 2) * py + (1 + 2 * q - q ^ 2) ≤ 2 * (1 + q ^ 2) * b else 2 * (1 + q ^ 2) * b + (1 + 2 * q - q ^ 2) ≤ 2 * (1 + q ^ 2) * py) ∨
  2 * ((if xor fx fy then 2 * q else 1 - q ^ 2) * (if fx then px - a else a - px) + (if xor fx fy then 1 - q ^ 2 else 2 * q) * (if fy then py - b else b - py)) + (1 + q ^ 2) ≤ 0

theorem role_opt {fx fy : Bool} {X Y D z₁ z₂ p c s q g₁ g₂ a b px py : ℝ} (hp : 0 < p) (hc : c * (1 + q ^ 2) = 1 - q ^ 2) (hs : s * (1 + q ^ 2) = 2 * q)
    (h1 : c ^ 2 + s ^ 2 = 1)
    (h : Role fx fy X Y D (z₁ - p * (c + s) / 2) (z₂ - p * (c + s) / 2) p c s) (e1 : z₁ = g₁ + p * px) (e2 : z₂ = g₂ + p * py)
    (ea : (if fx then X else X + D) = g₁ + p * a) (eb : (if fy then Y else Y + D) = g₂ + p * b) : Opt fx fy a b px py q := by
  have Q : 0 < 1 + q ^ 2 := by positivity
  have sm : (c + s) * (1 + q ^ 2) = 1 + 2 * q - q ^ 2 := by linarith
  have key : ∀ {u v : ℝ}, u * p + p * (c + s) / 2 ≤ v * p → 2 * (1 + q ^ 2) * u + (1 + 2 * q - q ^ 2) ≤ 2 * (1 + q ^ 2) * v := by
    intro u v h
    have h' : u + (c + s) / 2 ≤ v := le_of_mul_le_mul_right (by linarith) hp
    have := mul_le_mul_of_nonneg_left h' (show 0 ≤ 2 * (1 + q ^ 2) by linarith)
    rw [← sm]; linarith
  have edge : ∀ {u v : ℝ}, (u * p + p * (c + s) / 2) * c + (v * p + p * (c + s) / 2) * s ≤ p * (s * c) →
      2 * ((1 - q ^ 2) * u + 2 * q * v) + (1 + q ^ 2) ≤ 0 := by
    intro u v h
    have e : (u * p + p * (c + s) / 2) * c + (v * p + p * (c + s) / 2) * s = (c * u + s * v + (c ^ 2 + s ^ 2) / 2) * p + p * (s * c) := by ring
    rw [e, h1] at h
    have h' : c * u + s * v + 1 / 2 ≤ 0 := by
      by_contra g; have := mul_pos (not_le.1 g) hp; linarith
    have := mul_le_mul_of_nonneg_left h' (show 0 ≤ 2 * (1 + q ^ 2) by linarith)
    rw [← hc, ← hs]; linarith
  unfold Role At depth at h
  unfold Opt
  subst e1 e2
  rcases h with h | h | h
  · left; cases fx <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h ea ⊢ <;> apply key <;> linarith
  · right; left; cases fy <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h eb ⊢ <;> apply key <;> linarith
  · right; right
    cases fx <;> cases fy <;> simp only [Bool.xor_self, Bool.false_xor, Bool.xor_false, Bool.false_eq_true, ite_false, ite_true] at h ea eb ⊢
    · apply edge
      rw [show (a - px) * p + p * (c + s) / 2 = X + D - (g₁ + p * px - p * (c + s) / 2) by rw [ea]; ring,
        show (b - py) * p + p * (c + s) / 2 = Y + D - (g₂ + p * py - p * (c + s) / 2) by rw [eb]; ring]; exact h
    · rw [add_comm (2 * q * (a - px))]; apply edge
      rw [show (a - px) * p + p * (c + s) / 2 = X + D - (g₁ + p * px - p * (c + s) / 2) by rw [ea]; ring,
        show (py - b) * p + p * (c + s) / 2 = g₂ + p * py - p * (c + s) / 2 + p * (c + s) - Y by rw [eb]; ring]; linarith
    · rw [add_comm (2 * q * (px - a))]; apply edge
      rw [show (px - a) * p + p * (c + s) / 2 = g₁ + p * px - p * (c + s) / 2 + p * (c + s) - X by rw [ea]; ring,
        show (b - py) * p + p * (c + s) / 2 = Y + D - (g₂ + p * py - p * (c + s) / 2) by rw [eb]; ring]; linarith
    · apply edge
      rw [show (px - a) * p + p * (c + s) / 2 = g₁ + p * px - p * (c + s) / 2 + p * (c + s) - X by rw [ea]; ring,
        show (py - b) * p + p * (c + s) / 2 = g₂ + p * py - p * (c + s) / 2 + p * (c + s) - Y by rw [eb]; ring]; exact h

open Tilt
/-- all conditions, in the unknowns v -/
structure Scaled (v : ℕ → ℝ) : Prop where
  xl0 : 0 ≤ v 9
  xr0 : v 11 + v 2 ≤ 0
  yl0 : 0 ≤ v 18
  yt0 : v 24 + v 6 ≤ 0
  rw00 : v 9 + v 0 ≤ v 10
  cl00 : v 18 + v 0 ≤ v 21
  rw01 : v 10 + v 1 ≤ v 11
  cl01 : v 21 + v 3 ≤ v 24
  xl1 : 0 ≤ v 12
  xr1 : v 14 + v 5 ≤ 0
  yl1 : 0 ≤ v 19
  yt1 : v 25 + v 7 ≤ 0
  rw10 : v 12 + v 3 ≤ v 13
  cl10 : v 19 + v 1 ≤ v 22
  rw11 : v 13 + v 4 ≤ v 14
  cl11 : v 22 + v 4 ≤ v 25
  xl2 : 0 ≤ v 15
  xr2 : v 17 + v 8 ≤ 0
  yl2 : 0 ≤ v 20
  yt2 : v 26 + v 8 ≤ 0
  rw20 : v 15 + v 6 ≤ v 16
  cl20 : v 20 + v 2 ≤ v 23
  rw21 : v 16 + v 7 ≤ v 17
  cl21 : v 23 + v 5 ≤ v 26
  up00 : v 9 + v 0 ≤ v 13 ∨ v 18 + v 0 ≤ v 22
  dn00 : v 12 + v 3 ≤ v 10 ∨ v 19 + v 1 ≤ v 21
  up01 : v 10 + v 1 ≤ v 14 ∨ v 19 + v 1 ≤ v 23
  dn01 : v 13 + v 4 ≤ v 11 ∨ v 20 + v 2 ≤ v 22
  up10 : v 12 + v 3 ≤ v 16 ∨ v 21 + v 3 ≤ v 25
  dn10 : v 15 + v 6 ≤ v 13 ∨ v 22 + v 4 ≤ v 24
  up11 : v 13 + v 4 ≤ v 17 ∨ v 22 + v 4 ≤ v 26
  dn11 : v 16 + v 7 ≤ v 14 ∨ v 23 + v 5 ≤ v 25

/-- the unknowns determine the table -/
structure Eqs (X Y D : Fin 3 → Fin 3 → ℝ) (z₁ z₂ p : ℝ) (r k : ℕ) (v : ℕ → ℝ) : Prop where
  d00 : D 0 0 = 1 / 3 + p * v 0
  d01 : D 0 1 = 1 / 3 + p * v 1
  d02 : D 0 2 = 1 / 3 + p * v 2
  d10 : D 1 0 = 1 / 3 + p * v 3
  d11 : D 1 1 = 1 / 3 + p * v 4
  d12 : D 1 2 = 1 / 3 + p * v 5
  d20 : D 2 0 = 1 / 3 + p * v 6
  d21 : D 2 1 = 1 / 3 + p * v 7
  d22 : D 2 2 = 1 / 3 + p * v 8
  x00 : X 0 0 = 0 / 3 + p * v 9
  x01 : X 0 1 = 1 / 3 + p * v 10
  x02 : X 0 2 = 2 / 3 + p * v 11
  x10 : X 1 0 = 0 / 3 + p * v 12
  x11 : X 1 1 = 1 / 3 + p * v 13
  x12 : X 1 2 = 2 / 3 + p * v 14
  x20 : X 2 0 = 0 / 3 + p * v 15
  x21 : X 2 1 = 1 / 3 + p * v 16
  x22 : X 2 2 = 2 / 3 + p * v 17
  y00 : Y 0 0 = 0 / 3 + p * v 18
  y01 : Y 0 1 = 0 / 3 + p * v 19
  y02 : Y 0 2 = 0 / 3 + p * v 20
  y10 : Y 1 0 = 1 / 3 + p * v 21
  y11 : Y 1 1 = 1 / 3 + p * v 22
  y12 : Y 1 2 = 1 / 3 + p * v 23
  y20 : Y 2 0 = 2 / 3 + p * v 24
  y21 : Y 2 1 = 2 / 3 + p * v 25
  y22 : Y 2 2 = 2 / 3 + p * v 26
  z1 : z₁ = k / 3 + p * v 27
  z2 : z₂ = r / 3 + p * v 28

theorem eqs_vals {X Y D : Fin 3 → Fin 3 → ℝ} {z₁ z₂ p : ℝ} {r k : ℕ} (hp : 0 < p) : Eqs X Y D z₁ z₂ p r k (vals X Y D z₁ z₂ p r k) := by
  constructor <;> simp only [vals] <;> field_simp <;> ring

theorem scaled {X Y D : Fin 3 → Fin 3 → ℝ} {z₁ z₂ p c s : ℝ} {r k : ℕ} {v : ℕ → ℝ} (H : Conf X Y D z₁ z₂ p c s r k) (E : Eqs X Y D z₁ z₂ p r k v) : Scaled v := by
  have hp := H.hp
  have L : ∀ {a b : ℝ}, p * a ≤ p * b → a ≤ b := fun h => le_of_mul_le_mul_left h hp
  constructor
  · have h := H.xl 0; apply L; linarith [E.x00]
  · have h := H.xr 0; apply L; linarith [E.x02, E.d02]
  · have h := H.yl 0; apply L; linarith [E.y00]
  · have h := H.yt 0; apply L; linarith [E.y20, E.d20]
  · have h := (H.row 0).1; apply L; linarith [E.x00, E.d00, E.x01]
  · have h := (H.col 0).1; apply L; linarith [E.y00, E.d00, E.y10]
  · have h := (H.row 0).2; apply L; linarith [E.x01, E.d01, E.x02]
  · have h := (H.col 0).2; apply L; linarith [E.y10, E.d10, E.y20]
  · have h := H.xl 1; apply L; linarith [E.x10]
  · have h := H.xr 1; apply L; linarith [E.x12, E.d12]
  · have h := H.yl 1; apply L; linarith [E.y01]
  · have h := H.yt 1; apply L; linarith [E.y21, E.d21]
  · have h := (H.row 1).1; apply L; linarith [E.x10, E.d10, E.x11]
  · have h := (H.col 1).1; apply L; linarith [E.y01, E.d01, E.y11]
  · have h := (H.row 1).2; apply L; linarith [E.x11, E.d11, E.x12]
  · have h := (H.col 1).2; apply L; linarith [E.y11, E.d11, E.y21]
  · have h := H.xl 2; apply L; linarith [E.x20]
  · have h := H.xr 2; apply L; linarith [E.x22, E.d22]
  · have h := H.yl 2; apply L; linarith [E.y02]
  · have h := H.yt 2; apply L; linarith [E.y22, E.d22]
  · have h := (H.row 2).1; apply L; linarith [E.x20, E.d20, E.x21]
  · have h := (H.col 2).1; apply L; linarith [E.y02, E.d02, E.y12]
  · have h := (H.row 2).2; apply L; linarith [E.x21, E.d21, E.x22]
  · have h := (H.col 2).2; apply L; linarith [E.y12, E.d12, E.y22]
  · rcases H.up 0 1 0 1 (by decide) (by decide) with h | h
    · left; apply L; linarith [E.x00, E.d00, E.x11]
    · right; apply L; linarith [E.y00, E.d00, E.y11]
  · rcases H.dn 0 1 0 1 (by decide) (by decide) with h | h
    · left; apply L; linarith [E.x10, E.d10, E.x01]
    · right; apply L; linarith [E.y01, E.d01, E.y10]
  · rcases H.up 0 1 1 2 (by decide) (by decide) with h | h
    · left; apply L; linarith [E.x01, E.d01, E.x12]
    · right; apply L; linarith [E.y01, E.d01, E.y12]
  · rcases H.dn 0 1 1 2 (by decide) (by decide) with h | h
    · left; apply L; linarith [E.x11, E.d11, E.x02]
    · right; apply L; linarith [E.y02, E.d02, E.y11]
  · rcases H.up 1 2 0 1 (by decide) (by decide) with h | h
    · left; apply L; linarith [E.x10, E.d10, E.x21]
    · right; apply L; linarith [E.y10, E.d10, E.y21]
  · rcases H.dn 1 2 0 1 (by decide) (by decide) with h | h
    · left; apply L; linarith [E.x20, E.d20, E.x11]
    · right; apply L; linarith [E.y11, E.d11, E.y20]
  · rcases H.up 1 2 1 2 (by decide) (by decide) with h | h
    · left; apply L; linarith [E.x11, E.d11, E.x22]
    · right; apply L; linarith [E.y11, E.d11, E.y22]
  · rcases H.dn 1 2 1 2 (by decide) (by decide) with h | h
    · left; apply L; linarith [E.x21, E.d21, E.x12]
    · right; apply L; linarith [E.y12, E.d12, E.y21]
end F10
