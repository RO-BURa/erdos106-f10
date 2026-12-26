/- The results on one tilted square, stated for open squares in the plane. `OneTilted` is defined in `Squares.lean`, `one_tilted_bound` (Theorem 5) is in `Chord.lean`. -/
import F10.Chord
namespace F10
open Finset
variable {ι : Type} [Fintype ι] {x y d : ι → ℝ} {x₀ y₀ p c s : ℝ}

/-- the closed half-plane beyond the side of P that faces the corner (fx, fy) of its box: lower left, upper left, lower right, upper right -/
def beyond (fx fy : Bool) (x₀ y₀ p c s : ℝ) : Set (ℝ × ℝ) :=
  match fx, fy with
  | false, false => {q | (q.1 - x₀) * c + (q.2 - y₀) * s ≤ -(p / 2)}
  | false, true => {q | (q.1 - x₀) * s - (q.2 - y₀) * c ≤ -(p / 2)}
  | true, false => {q | p / 2 ≤ (q.1 - x₀) * s - (q.2 - y₀) * c}
  | true, true => {q | p / 2 ≤ (q.1 - x₀) * c + (q.2 - y₀) * s}

omit [Fintype ι] in
theorem OneTilted.at_of_beyond (H : OneTilted x y d x₀ y₀ p c s) (i : ι) (fx fy : Bool)
    (h : openSquare (x i) (y i) (d i) 1 0 ⊆ beyond fx fy x₀ y₀ p c s) :
    At fx fy (x₀ - p * (c + s) / 2) (y₀ - p * (c + s) / 2) p c s (x i - d i / 2) (y i - d i / 2) (d i) := by
  have one : |(1:ℝ)| = 1 := abs_one
  have mone : |(-1:ℝ)| = 1 := by rw [abs_neg, abs_one]
  have h1 : (1:ℝ) ^ 2 + 0 ^ 2 = 1 := by norm_num
  have e : p * (c * c + s * s) = p := by have := H.unit; rw [show c * c + s * s = 1 by linarith, mul_one]
  cases fx <;> cases fy <;> simp only [At, depth, Bool.xor_self, Bool.false_xor, Bool.xor_false, Bool.false_eq_true, ite_false, ite_true]
  · have := limit (A := (x i - x₀) * c + (y i - y₀) * s) (B := d i / 2 * (c + s)) (M := -(p / 2)) (fun t t0 t1 => by
      have := h (mem_scaled (H.hd i) h1 t0 t1 one one); simp only [beyond, Set.mem_ofPred_eq] at this; linarith)
    linarith
  · have := limit (A := (x i - x₀) * s - (y i - y₀) * c) (B := d i / 2 * (c + s)) (M := -(p / 2)) (fun t t0 t1 => by
      have := h (mem_scaled (H.hd i) h1 t0 t1 one mone); simp only [beyond, Set.mem_ofPred_eq] at this; linarith)
    linarith
  · have := limit (A := -((x i - x₀) * s - (y i - y₀) * c)) (B := d i / 2 * (c + s)) (M := -(p / 2)) (fun t t0 t1 => by
      have := h (mem_scaled (H.hd i) h1 t0 t1 mone one); simp only [beyond, Set.mem_ofPred_eq] at this; linarith)
    linarith
  · have := limit (A := -((x i - x₀) * c + (y i - y₀) * s)) (B := d i / 2 * (c + s)) (M := -(p / 2)) (fun t t0 t1 => by
      have := h (mem_scaled (H.hd i) h1 t0 t1 mone mone); simp only [beyond, Set.mem_ofPred_eq] at this; linarith)
    linarith

omit [Fintype ι] in
theorem OneTilted.out (H : OneTilted x y d x₀ y₀ p c s) (i : ι) (h : Disjoint (openSquare (x i) (y i) (d i) 1 0) (box x₀ y₀ p c s)) :
    Outside (x₀ - p * (c + s) / 2) (y₀ - p * (c + s) / 2) (p * (c + s)) (x i - d i / 2) (y i - d i / 2) (d i) :=
  outside_of_disjoint (H.hd i) (mul_pos H.hp (add_pos H.hc H.hs)) h

/-- **Theorem 9 (a).** If all upright squares that meet the box of P lie beyond the same side of P, the total is at most k. -/
theorem one_corner {k : ℕ} (hk : 0 < k) (H : OneTilted x y d x₀ y₀ p c s) (hc : Fintype.card ι = k ^ 2) (fx fy : Bool)
    (h : ∀ i, Disjoint (openSquare (x i) (y i) (d i) 1 0) (box x₀ y₀ p c s) ∨ openSquare (x i) (y i) (d i) 1 0 ⊆ beyond fx fy x₀ y₀ p c s) :
    p + ∑ i, d i ≤ k := by
  obtain ⟨b0, b1, b2, b3⟩ := bounds H.hp H.unit H.hc.le H.hs.le H.insideP
  exact enter_one_corner hk H.uprights hc H.hp H.hc H.hs H.unit b0 (by linarith) b2 (by linarith) fx fy
    (fun i => (h i).imp (H.out i) (H.at_of_beyond i fx fy))

/-- **Theorem 9 (a), special case.** If at most one upright square meets the box of P, the total is at most k. -/
theorem at_most_one {k : ℕ} (hk : 0 < k) (H : OneTilted x y d x₀ y₀ p c s) (hc : Fintype.card ι = k ^ 2) (m : ι)
    (h : ∀ i, i ≠ m → Disjoint (openSquare (x i) (y i) (d i) 1 0) (box x₀ y₀ p c s)) : p + ∑ i, d i ≤ k := by
  obtain ⟨b0, b1, b2, b3⟩ := bounds H.hp H.unit H.hc.le H.hs.le H.insideP
  have go : ∀ fx fy, (Outside (x₀ - p * (c + s) / 2) (y₀ - p * (c + s) / 2) (p * (c + s)) (x m - d m / 2) (y m - d m / 2) (d m) ∨
      At fx fy (x₀ - p * (c + s) / 2) (y₀ - p * (c + s) / 2) p c s (x m - d m / 2) (y m - d m / 2) (d m)) → p + ∑ i, d i ≤ k := by
    intro fx fy hm
    refine enter_one_corner hk H.uprights hc H.hp H.hc H.hs H.unit b0 (by linarith) b2 (by linarith) fx fy (fun i => ?_)
    by_cases e : i = m
    · subst e; exact hm
    · exact .inl (H.out i (h i e))
  rcases H.enters m with a | ⟨fx, fy, a⟩
  · exact go false false (.inl a)
  · exact go fx fy (.inr a)

/-- **Theorem 9 (b).** If only two upright squares m and n meet the box of P, and they lie beyond opposite sides of P, the total is at most k. -/
theorem two_opposite {k : ℕ} (hk : 0 < k) (H : OneTilted x y d x₀ y₀ p c s) (hc : Fintype.card ι = k ^ 2) (m n : ι) (fy : Bool)
    (hm : openSquare (x m) (y m) (d m) 1 0 ⊆ beyond false fy x₀ y₀ p c s) (hn : openSquare (x n) (y n) (d n) 1 0 ⊆ beyond true (!fy) x₀ y₀ p c s)
    (h : ∀ i, i ≠ m → i ≠ n → Disjoint (openSquare (x i) (y i) (d i) 1 0) (box x₀ y₀ p c s)) : p + ∑ i, d i ≤ k := by
  obtain ⟨b0, b1, b2, b3⟩ := bounds H.hp H.unit H.hc.le H.hs.le H.insideP
  have am := H.at_of_beyond m _ _ hm
  have an := H.at_of_beyond n _ _ hn
  have o := fun i a b => H.out i (h i a b)
  cases fy
  · simp only [At, depth, Bool.xor_self, Bool.not_false, Bool.false_eq_true, ite_false, ite_true] at am an
    exact enter_opposite hk H.uprights hc H.hp H.hc H.hs H.unit b0 (by linarith) b2 (by linarith) m n am an o
  · simp only [At, depth, Bool.false_xor, Bool.not_true, Bool.xor_false, Bool.false_eq_true, ite_false, ite_true] at am an
    refine enter_opposite hk H.uprights.flipy hc (X := x₀ - p * (c + s) / 2) (Y := 1 - (y₀ + p * (c + s) / 2)) H.hp H.hs H.hc (by have := H.unit; linarith)
      b0 (by linarith) (by linarith) (by linarith) m n (by linarith) (by linarith) (fun i a b => ?_)
    rcases o i a b with q | q | q | q
    exacts [.inl q, .inr (.inl (by linarith)), .inr (.inr (.inr (by linarith))), .inr (.inr (.inl (by linarith)))]

#print axioms one_corner
#print axioms at_most_one
#print axioms two_opposite
end F10
