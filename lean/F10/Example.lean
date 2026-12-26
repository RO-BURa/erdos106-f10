/- The hypotheses can be met: one tilted and one upright square (k = 1), so the theorems are not empty. -/
import F10.Final
namespace F10

theorem example_packing : OneTilted (ι := Fin 1) (fun _ => 1/8) (fun _ => 1/8) (fun _ => 1/4) (2/3) (2/3) (1/4) (3/5) (4/5) where
  hp := by norm_num
  hc := by norm_num
  hs := by norm_num
  unit := by norm_num
  hd _ := by norm_num
  insideP := by
    rintro ⟨a, b⟩ ⟨h1, h2⟩
    rw [abs_lt] at h1 h2; simp only at h1 h2 ⊢
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  inside := by
    intro _ q hq; have h := mem_upright.1 hq
    exact ⟨by linarith [h.1.1], by linarith [h.1.2], by linarith [h.2.1], by linarith [h.2.2]⟩
  disj i j h := absurd (Subsingleton.elim i j) h
  disjP := by
    intro _; rw [Set.disjoint_left]; rintro ⟨a, b⟩ hq ⟨h1, h2⟩
    have h := (mem_upright.1 hq).1.2
    rw [abs_lt] at h1 h2; simp only at h h1 h2
    linarith

/-- two tilted squares and no upright one (k = 1) -/
theorem example_two : Tilted (ι := Fin 0) (κ := Fin 2) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun l => if l = 0 then 1/4 else 3/4) (fun l => if l = 0 then 1/4 else 3/4)
    (fun _ => 1/4) (fun _ => 3/5) (fun _ => 4/5) where
  hd i := i.elim0
  hp _ := by norm_num
  hc _ := by norm_num
  hs _ := by norm_num
  unit _ := by norm_num
  inside i := i.elim0
  insideT := by
    rintro l ⟨a, b⟩ ⟨h1, h2⟩
    rw [abs_lt] at h1 h2
    fin_cases l <;> norm_num at h1 h2 ⊢ <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  disj i := i.elim0
  disjT := by
    have key : ∀ q : ℝ × ℝ, q ∈ openSquare (1/4) (1/4) (1/4) (3/5) (4/5) → q ∈ openSquare (3/4) (3/4) (1/4) (3/5) (4/5) → False := by
      rintro ⟨a, b⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
      rw [abs_lt] at h1 h2 h3 h4; simp only at h1 h2 h3 h4; linarith
    intro l m h
    rw [Set.disjoint_left]
    intro q h1 h2
    fin_cases l <;> fin_cases m
    · exact absurd rfl h
    · exact key q (by simpa using h1) (by simpa using h2)
    · exact key q (by simpa using h2) (by simpa using h1)
    · exact absurd rfl h
  disjX i := i.elim0
end F10
