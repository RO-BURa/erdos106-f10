/- Theorem 9 (a) for every corner, and Theorem 9 (b): two squares entering at opposite corners. -/
import F10.StandIn
namespace F10
open Finset
variable {ι : Type} [Fintype ι]

theorem Uprights.flipx {x y d : ι → ℝ} (H : Uprights x y d) : Uprights (fun i => 1 - x i - d i) y d where
  pos := H.pos
  x0 i := by have := H.x1 i; linarith
  x1 i := by have := H.x0 i; linarith
  y0 := H.y0
  y1 := H.y1
  sep i j hij := (H.sep i j hij).imp (fun h => h.elim (fun h => .inr (by linarith)) (fun h => .inl (by linarith))) id

theorem Uprights.swap {x y d : ι → ℝ} (H : Uprights x y d) : Uprights y x d :=
  ⟨H.pos, H.y0, H.y1, H.x0, H.x1, fun i j h => (H.sep i j h).symm⟩

theorem Uprights.flipy {x y d : ι → ℝ} (H : Uprights x y d) : Uprights x (fun i => 1 - y i - d i) d := H.swap.flipx.swap

/-- outside the box -/
def Outside (X Y w x y d : ℝ) : Prop := x + d ≤ X ∨ X + w ≤ x ∨ y + d ≤ Y ∨ Y + w ≤ y

/-- depth of a square in x or y, from the near side of the box (`far = false`) or the far side -/
def depth (far : Bool) (X w x d : ℝ) : ℝ := if far then X + w - x else x + d - X

/-- entering at the corner (fx, fy); the legs of the corner triangle are exchanged for the corners lower right and upper left -/
def At (fx fy : Bool) (X Y p c s x y d : ℝ) : Prop :=
  if xor fx fy then depth fx X (p * (c + s)) x d * s + depth fy Y (p * (c + s)) y d * c ≤ p * (s * c)
  else depth fx X (p * (c + s)) x d * c + depth fy Y (p * (c + s)) y d * s ≤ p * (s * c)

/-- **Theorem 9 (a).** All entering squares enter at the same corner. -/
theorem enter_one_corner {k : ℕ} (hk : 0 < k) {x y d : ι → ℝ} (H : Uprights x y d) (hc : Fintype.card ι = k ^ 2) {X Y p c s : ℝ}
    (hp : 0 < p) (c0 : 0 < c) (s0 : 0 < s) (h1 : c ^ 2 + s ^ 2 = 1) (X0 : 0 ≤ X) (X1 : X + p * (c + s) ≤ 1) (Y0 : 0 ≤ Y) (Y1 : Y + p * (c + s) ≤ 1)
    (fx fy : Bool) (E : ∀ i, Outside X Y (p * (c + s)) (x i) (y i) (d i) ∨ At fx fy X Y p c s (x i) (y i) (d i)) : p + ∑ i, d i ≤ k := by
  have h1' : s ^ 2 + c ^ 2 = 1 := by linarith
  cases fx <;> cases fy
  · refine enter_lower_left hk H hc hp c0 s0 h1 X0 X1 Y0 Y1 (fun i => (E i).imp id (fun h => ?_))
    simp only [At, depth, Bool.xor_self, Bool.false_eq_true, ite_false] at h; exact h
  · refine enter_lower_left hk H.flipy hc (X := X) (Y := 1 - Y - p * (c + s)) hp s0 c0 h1' X0 (by linarith) (by linarith) (by linarith) (fun i => (E i).imp ?_ (fun h => ?_))
    · rintro (h | h | h | h)
      exacts [.inl h, .inr (.inl (by linarith)), .inr (.inr (.inr (by linarith))), .inr (.inr (.inl (by linarith)))]
    · simp only [At, depth, Bool.false_xor, Bool.false_eq_true, ite_false, ite_true] at h; linarith
  · refine enter_lower_left hk H.flipx hc (X := 1 - X - p * (c + s)) (Y := Y) hp s0 c0 h1' (by linarith) (by linarith) Y0 (by linarith) (fun i => (E i).imp ?_ (fun h => ?_))
    · rintro (h | h | h | h)
      exacts [.inr (.inl (by linarith)), .inl (by linarith), .inr (.inr (.inl h)), .inr (.inr (.inr (by linarith)))]
    · simp only [At, depth, Bool.xor_false, Bool.false_eq_true, ite_false, ite_true] at h; linarith
  · refine enter_lower_left hk H.flipx.flipy hc (X := 1 - X - p * (c + s)) (Y := 1 - Y - p * (c + s)) hp c0 s0 h1 (by linarith) (by linarith) (by linarith) (by linarith) (fun i => (E i).imp ?_ (fun h => ?_))
    · rintro (h | h | h | h)
      exacts [.inr (.inl (by linarith)), .inl (by linarith), .inr (.inr (.inr (by linarith))), .inr (.inr (.inl (by linarith)))]
    · simp only [At, depth, Bool.xor_self, Bool.false_eq_true, ite_false, ite_true] at h; linarith

/-- Two squares m, n at the lower left and the upper right corner, not both too high: a free interval on x. -/
theorem opposite_aux {k : ℕ} (hk : 0 < k) {x y d : ι → ℝ} (H : Uprights x y d) (hc : Fintype.card ι = k ^ 2) {X Y p c s : ℝ}
    (hp : 0 < p) (c0 : 0 < c) (s0 : 0 < s) (h1 : c ^ 2 + s ^ 2 = 1) (X0 : 0 ≤ X) (X1 : X + p * (c + s) ≤ 1) (Y0 : 0 ≤ Y) (Y1 : Y + p * (c + s) ≤ 1)
    (m n : ι) (hm : (x m + d m - X) * c + (y m + d m - Y) * s ≤ p * (s * c))
    (hn : (X + p * (c + s) - x n) * c + (Y + p * (c + s) - y n) * s ≤ p * (s * c))
    (E : ∀ i, i ≠ m → i ≠ n → Outside X Y (p * (c + s)) (x i) (y i) (d i))
    (hg : y m + d m - Y ≤ p * (c + s - 1) ∨ Y + p * (c + s) - y n ≤ p * (c + s - 1)) : p + ∑ i, d i ≤ k := by
  have u1 : 1 < c + s := by have := mul_pos c0 s0; nlinarith
  have hh : 0 < p * (c + s - 1) := mul_pos hp (by linarith)
  have s1 : s ≤ 1 := by nlinarith
  -- it suffices to have an interval on which a too high square is not met
  have main : ∀ a, X ≤ a → a + p ≤ X + p * (c + s) →
      (y m + d m - Y ≤ p * (c + s - 1) ∨ x m + d m ≤ a) → (Y + p * (c + s) - y n ≤ p * (c + s - 1) ∨ a + p ≤ x n) → p + ∑ i, d i ≤ k := by
    intro a a0 a1 hm' hn'
    refine stand_in hk H hc (a := a) hp (by linarith) (by linarith) (fun t t0 t1 => ?_)
    -- the free gap on the line
    obtain ⟨lo, hi, l0, l1, l2, l3, l4⟩ : ∃ lo hi : ℝ, Y ≤ lo ∧ hi ≤ Y + p * (c + s) ∧ p ≤ hi - lo ∧
        (m ∈ on x d t → y m + d m ≤ lo) ∧ (n ∈ on x d t → hi ≤ y n) := by
      by_cases em : m ∈ on x d t <;> by_cases en : n ∈ on x d t
      · have e1 := mem_on.1 em; have e2 := mem_on.1 en
        have g1 := hm'.resolve_right (by rw [not_le]; linarith [e1.2])
        have g2 := hn'.resolve_right (by rw [not_le]; linarith [e2.1])
        -- both squares meet the line
        have r : p * (c + s) ≤ (x m + d m - X) + (X + p * (c + s) - x n) := by linarith [e1.2, e2.1]
        have r' := mul_le_mul_of_nonneg_right r c0.le
        have q : ((y m + d m - Y) + (Y + p * (c + s) - y n)) * s ≤ p * (c + s - 1) * s := by
          have e : p * (c ^ 2 + s ^ 2) = p := by rw [h1, mul_one]
          have := mul_nonneg hp.le (sub_nonneg.2 s1)
          linarith
        have q' := le_of_mul_le_mul_right q s0
        refine ⟨max Y (y m + d m), min (Y + p * (c + s)) (y n), le_max_left _ _, min_le_left _ _, ?_, fun _ => le_max_right _ _, fun _ => min_le_right _ _⟩
        rcases max_cases Y (y m + d m) with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases min_cases (Y + p * (c + s)) (y n) with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h, h'] <;> linarith
      · have e1 := mem_on.1 em
        have g1 := hm'.resolve_right (by rw [not_le]; linarith [e1.2])
        exact ⟨Y + p * (c + s - 1), Y + p * (c + s), by linarith, le_rfl, by linarith, fun _ => by linarith, fun h => absurd h en⟩
      · have e2 := mem_on.1 en
        have g2 := hn'.resolve_right (by rw [not_le]; linarith [e2.1])
        exact ⟨Y, Y + p, le_rfl, by linarith, by linarith, fun h => absurd h em, fun _ => by linarith⟩
      · exact ⟨Y, Y + p, le_rfl, by linarith, by linarith, fun h => absurd h em, fun h => absurd h en⟩
    have := disj_sum_gap (on x d t) y d (fun i _ => H.pos i) (lo := lo) (hi := hi) (by linarith) (by linarith)
      (fun i _ => ⟨H.y0 i, H.y1 i⟩) H.ysep (fun i hi' => ?_)
    · linarith
    · by_cases em : i = m
      · left; subst em; exact l3 hi'
      by_cases en : i = n
      · right; subst en; exact l4 hi'
      rw [mem_on] at hi'
      rcases E i em en with h | h | h | h
      · linarith [hi'.2]
      · linarith [hi'.1]
      · left; linarith
      · right; linarith
  rcases legs hp c0 s0 h1 hm with r1 | g1
  · -- m is not deep in x
    rcases legs hp c0 s0 h1 hn with r2 | g2
    · rcases hg with g | g
      · exact main X le_rfl (by linarith) (.inl g) (.inr (by linarith))
      · exact main (X + p * (c + s - 1)) (by linarith) (by linarith) (.inr (by linarith)) (.inl g)
    · exact main (X + p * (c + s - 1)) (by linarith) (by linarith) (.inr (by linarith)) (.inl g2)
  · rcases legs hp c0 s0 h1 hn with r2 | g2
    · exact main X le_rfl (by linarith) (.inl g1) (.inr (by linarith))
    · exact main X le_rfl (by linarith) (.inl g1) (.inl g2)

/-- **Theorem 9 (b)**, lower left and upper right corner. -/
theorem enter_opposite {k : ℕ} (hk : 0 < k) {x y d : ι → ℝ} (H : Uprights x y d) (hc : Fintype.card ι = k ^ 2) {X Y p c s : ℝ}
    (hp : 0 < p) (c0 : 0 < c) (s0 : 0 < s) (h1 : c ^ 2 + s ^ 2 = 1) (X0 : 0 ≤ X) (X1 : X + p * (c + s) ≤ 1) (Y0 : 0 ≤ Y) (Y1 : Y + p * (c + s) ≤ 1)
    (m n : ι) (hm : (x m + d m - X) * c + (y m + d m - Y) * s ≤ p * (s * c))
    (hn : (X + p * (c + s) - x n) * c + (Y + p * (c + s) - y n) * s ≤ p * (s * c))
    (E : ∀ i, i ≠ m → i ≠ n → Outside X Y (p * (c + s)) (x i) (y i) (d i)) : p + ∑ i, d i ≤ k := by
  by_cases hg : y m + d m - Y ≤ p * (c + s - 1) ∨ Y + p * (c + s) - y n ≤ p * (c + s - 1)
  · exact opposite_aux hk H hc hp c0 s0 h1 X0 X1 Y0 Y1 m n hm hn E hg
  · rw [not_or] at hg
    have r1 := (legs hp c0 s0 h1 hm).resolve_right hg.1
    refine opposite_aux hk H.swap hc (X := Y) (Y := X) hp s0 c0 (by linarith) Y0 (by linarith) X0 (by linarith) m n (by linarith) (by linarith) (fun i a b => ?_) (.inl (by linarith))
    unfold Outside
    rcases E i a b with h | h | h | h
    exacts [.inr (.inr (.inl h)), .inr (.inr (.inr (by linarith))), .inl h, .inr (.inl (by linarith))]
end F10
