/- Theorem 16: any number of tilted squares. Each one is replaced by an upright square of the same side inside its box. -/
import F10.Main
import F10.Best
namespace F10
open Finset
variable {ι : Type} [Fintype ι]

/-- k² + 1 disjoint upright open squares in the unit square: total at most k (Baek, Koizumi, Ueoro) -/
theorem upright_total {k : ℕ} (hk : 0 < k) {x y d : ι → ℝ} (hd : ∀ i, 0 < d i) (hc : Fintype.card ι = k ^ 2 + 1)
    (inside : ∀ i, ∀ q ∈ openSquare (x i) (y i) (d i) 1 0, 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1)
    (disj : ∀ i j, i ≠ j → Disjoint (openSquare (x i) (y i) (d i) 1 0) (openSquare (x j) (y j) (d j) 1 0)) : ∑ i, d i ≤ k := by
  have b := fun i => bounds (hd i) (show (1:ℝ) ^ 2 + 0 ^ 2 = 1 by norm_num) zero_le_one le_rfl (inside i)
  have U : Uprights (fun i => x i - d i / 2) (fun i => y i - d i / 2) d := by
    refine ⟨hd, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
    · have := (b i).1; linarith
    · have := (b i).2.1; linarith
    · have := (b i).2.2.1; linarith
    · have := (b i).2.2.2; linarith
    · rcases upright_sep (hd i) (hd j) (disj i j hij) with (h | h) | (h | h)
      exacts [.inl (.inl (by linarith)), .inl (.inr (by linarith)), .inr (.inl (by linarith)), .inr (.inr (by linarith))]
  refine intervals hk U.x0 U.x1 (fun t => ?_) hc
  rw [load_on]
  have := disj_sum (on (fun i => x i - d i / 2) d t) (fun i => y i - d i / 2) d (fun i _ => U.pos i) 0 1 zero_le_one (fun i _ => ⟨U.y0 i, U.y1 i⟩) U.ysep
  linarith

/-- shift of the centre away from the near (`false`) or the far (`true`) side -/
noncomputable def shift (f : Bool) (h : ℝ) : ℝ := if f then -(h / 2) else h / 2

/-- the upright square of side p in the corner of the box opposite to (fx, fy) -/
noncomputable def stood (fx fy : Bool) (x₀ y₀ p c s : ℝ) : Set (ℝ × ℝ) := openSquare (x₀ + shift fx (p * (c + s - 1))) (y₀ + shift fy (p * (c + s - 1))) p 1 0

theorem sum_ge_one {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (h1 : c ^ 2 + s ^ 2 = 1) : 1 ≤ c + s := by
  have := mul_nonneg hc hs
  by_contra q; rw [not_le] at q
  have := mul_self_lt_mul_self (add_nonneg hc hs) q; linarith

theorem stood_sub (fx fy : Bool) {x₀ y₀ p c s : ℝ} (hp : 0 < p) (hc : 0 ≤ c) (hs : 0 ≤ s) (h1 : c ^ 2 + s ^ 2 = 1) : stood fx fy x₀ y₀ p c s ⊆ box x₀ y₀ p c s := by
  intro q hq
  have u1 := mul_le_mul_of_nonneg_left (sum_ge_one hc hs h1) hp.le
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := mem_upright.1 hq
  refine mem_upright.2 ?_
  cases fx <;> cases fy <;> simp only [shift, Bool.false_eq_true, ite_false, ite_true] at a1 a2 a3 a4 <;>
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- it lies strictly on P's side of the line of the side (fx, fy) -/
theorem stood_beyond (fx fy : Bool) {x₀ y₀ p c s : ℝ} (hp : 0 < p) (hc : 0 ≤ c) (hs : 0 ≤ s) (h1 : c ^ 2 + s ^ 2 = 1) :
    Disjoint (stood fx fy x₀ y₀ p c s) (beyond fx fy x₀ y₀ p c s) := by
  rw [Set.disjoint_left]
  intro q hq hb
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := mem_upright.1 hq
  have u1 := sum_ge_one hc hs h1
  have sq := mul_nonneg hp.le (sq_nonneg (c + s - 1))
  have e : p * (c ^ 2 + s ^ 2) = p := by rw [h1, mul_one]
  have pos : 0 < c ∨ 0 < s := by
    by_contra h; rw [not_or, not_lt, not_lt] at h; linarith
  -- strict or not, one of the two products is strict
  have comb : ∀ {A B : ℝ}, 0 < A → 0 < B → 0 < A * c + B * s := by
    intro A B hA hB
    rcases pos with h | h
    · have := mul_pos hA h; have := mul_nonneg hB.le hs; linarith
    · have := mul_pos hB h; have := mul_nonneg hA.le hc; linarith
  cases fx <;> cases fy <;> simp only [shift, beyond, Set.mem_ofPred_eq, Bool.false_eq_true, ite_false, ite_true] at a1 a2 a3 a4 hb
  · have := comb (sub_pos.2 a1) (sub_pos.2 a3); linarith
  · have := comb (sub_pos.2 a4) (sub_pos.2 a1); linarith
  · have := comb (sub_pos.2 a3) (sub_pos.2 a2); linarith
  · have := comb (sub_pos.2 a2) (sub_pos.2 a4); linarith

/-- **Theorem 16.** k² + 1 squares, each with its own tilt, their boxes in the unit square. For each square a side is chosen. Suppose that for any two squares
the boxes are disjoint, or the box of one of them lies beyond the chosen side of the other. Then the total is at most k. -/
theorem straighten {k : ℕ} (hk : 0 < k) (hcard : Fintype.card ι = k ^ 2 + 1) (x y p c s : ι → ℝ) (hp : ∀ i, 0 < p i) (hc : ∀ i, 0 ≤ c i) (hs : ∀ i, 0 ≤ s i)
    (h1 : ∀ i, c i ^ 2 + s i ^ 2 = 1) (inside : ∀ i, ∀ q ∈ openSquare (x i) (y i) (p i) (c i) (s i), 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1)
    (fx fy : ι → Bool)
    (h : ∀ i j, i ≠ j → Disjoint (box (x i) (y i) (p i) (c i) (s i)) (box (x j) (y j) (p j) (c j) (s j)) ∨
      box (x j) (y j) (p j) (c j) (s j) ⊆ beyond (fx i) (fy i) (x i) (y i) (p i) (c i) (s i) ∨
      box (x i) (y i) (p i) (c i) (s i) ⊆ beyond (fx j) (fy j) (x j) (y j) (p j) (c j) (s j)) : ∑ i, p i ≤ k := by
  have sub := fun i => stood_sub (x₀ := x i) (y₀ := y i) (fx i) (fy i) (hp i) (hc i) (hs i) (h1 i)
  have bey := fun i => stood_beyond (x₀ := x i) (y₀ := y i) (fx i) (fy i) (hp i) (hc i) (hs i) (h1 i)
  refine upright_total hk (x := fun i => x i + shift (fx i) (p i * (c i + s i - 1))) (y := fun i => y i + shift (fy i) (p i * (c i + s i - 1))) hp hcard
    (fun i q hq => ?_) (fun i j hij => ?_)
  · obtain ⟨b0, b1, b2, b3⟩ := bounds (hp i) (h1 i) (hc i) (hs i) (inside i)
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := mem_upright.1 (sub i hq)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rcases h i j hij with g | g | g
    · exact (g.mono_left (sub i)).mono_right (sub j)
    · exact (bey i).mono_right ((sub j).trans g)
    · exact ((bey j).mono_right ((sub i).trans g)).symm

/-- **Corollary 18.** The same with one more square P that need not satisfy any condition of this kind: total at most k + (2/3)(√2 - 1)/k. -/
theorem straighten_but_one {k : ℕ} (hk : 0 < k) (hcard : Fintype.card ι = k ^ 2) (x y p c s : ι → ℝ) (hp : ∀ i, 0 < p i) (hc : ∀ i, 0 ≤ c i) (hs : ∀ i, 0 ≤ s i)
    (h1 : ∀ i, c i ^ 2 + s i ^ 2 = 1) (inside : ∀ i, ∀ q ∈ openSquare (x i) (y i) (p i) (c i) (s i), 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1)
    (fx fy : ι → Bool)
    (h : ∀ i j, i ≠ j → Disjoint (box (x i) (y i) (p i) (c i) (s i)) (box (x j) (y j) (p j) (c j) (s j)) ∨
      box (x j) (y j) (p j) (c j) (s j) ⊆ beyond (fx i) (fy i) (x i) (y i) (p i) (c i) (s i) ∨
      box (x i) (y i) (p i) (c i) (s i) ⊆ beyond (fx j) (fy j) (x j) (y j) (p j) (c j) (s j))
    {x₀ y₀ p₀ c₀ s₀ : ℝ} (hp₀ : 0 < p₀) (hc₀ : 0 < c₀) (hs₀ : 0 < s₀) (h1₀ : c₀ ^ 2 + s₀ ^ 2 = 1)
    (inside₀ : ∀ q ∈ openSquare x₀ y₀ p₀ c₀ s₀, 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1)
    (h₀ : ∀ i, Disjoint (box (x i) (y i) (p i) (c i) (s i)) (openSquare x₀ y₀ p₀ c₀ s₀) ∨
      openSquare x₀ y₀ p₀ c₀ s₀ ⊆ beyond (fx i) (fy i) (x i) (y i) (p i) (c i) (s i)) :
    p₀ + ∑ i, p i ≤ k + 2 / 3 * (Real.sqrt 2 - 1) / k := by
  have sub := fun i => stood_sub (x₀ := x i) (y₀ := y i) (fx i) (fy i) (hp i) (hc i) (hs i) (h1 i)
  have bey := fun i => stood_beyond (x₀ := x i) (y₀ := y i) (fx i) (fy i) (hp i) (hc i) (hs i) (h1 i)
  refine one_tilted_best hk (x := fun i => x i + shift (fx i) (p i * (c i + s i - 1))) (y := fun i => y i + shift (fy i) (p i * (c i + s i - 1)))
    ⟨hp₀, hc₀, hs₀, h1₀, hp, inside₀, fun i q hq => ?_, fun i j hij => ?_, fun i => ?_⟩ hcard
  · obtain ⟨b0, b1, b2, b3⟩ := bounds (hp i) (h1 i) (hc i) (hs i) (inside i)
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := mem_upright.1 (sub i hq)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rcases h i j hij with g | g | g
    · exact (g.mono_left (sub i)).mono_right (sub j)
    · exact (bey i).mono_right ((sub j).trans g)
    · exact ((bey j).mono_right ((sub i).trans g)).symm
  · rcases h₀ i with g | g
    · exact g.mono_left (sub i)
    · exact (bey i).mono_right g

/-- **Corollary 17.** One tilted square: if 4 / (u² + 1) ≤ k p ≤ (u² + 1) / 2 with u = c + s, the total is at most k. -/
theorem sizes {k : ℕ} (hk : 0 < k) {x y d : ι → ℝ} {x₀ y₀ p c s : ℝ} (H : OneTilted x y d x₀ y₀ p c s) (hc : Fintype.card ι = k ^ 2)
    (lo : 4 ≤ k * p * ((c + s) ^ 2 + 1)) (hi : 2 * (k * p) ≤ (c + s) ^ 2 + 1) : p + ∑ i, d i ≤ k := by
  have K : (0:ℝ) < k := by exact_mod_cast hk
  have L0 : 0 < k * p := mul_pos K H.hp
  have m0 : 0 < c * s := mul_pos H.hc H.hs
  have um : (c + s) ^ 2 = 1 + 2 * (c * s) := by linarith [H.unit]
  rw [um] at lo hi
  refine le_of_mul_le_mul_left ?_ K
  rcases le_total ((k * p) ^ 2) 2 with h | h
  · have a := small hk H hc h
    have := mul_le_mul_of_nonneg_left lo L0.le
    linarith
  · have r0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have r2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    generalize Real.sqrt 2 = r at *
    have rL : r ≤ k * p := by by_contra q; rw [not_le] at q; nlinarith
    have q0 : 0 < r / k := div_pos r0 K
    have q1 : r / k ≤ p := by rw [div_le_iff₀ K]; linarith
    have kr : k * (r / k) = r := by field_simp
    have a := small hk (H.shrink q0 q1) hc (by rw [kr]; nlinarith)
    have e : r ^ 2 = 2 := by rw [sq]; exact r2
    rw [kr, e] at a
    linarith

#print axioms straighten
#print axioms straighten_but_one
#print axioms sizes
end F10
