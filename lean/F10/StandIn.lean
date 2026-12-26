/- Theorem 3 (stand-in) and Theorem 9 (a) for one tilted square P among upright squares.
Upright square i is [x i, x i + d i] × [y i, y i + d i]. P has side p, c = cos t, s = sin t > 0, and its box has the corner (X, Y) and side p (c + s). -/
import F10.Intervals
namespace F10
open Finset

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
/-- pairwise disjoint intervals in [A, B] -/
theorem disj_sum (S : Finset ι) (y d : ι → ℝ) (hd : ∀ i ∈ S, 0 < d i) :
    ∀ (A B : ℝ), A ≤ B → (∀ i ∈ S, A ≤ y i ∧ y i + d i ≤ B) → (∀ i ∈ S, ∀ j ∈ S, i ≠ j → y i + d i ≤ y j ∨ y j + d j ≤ y i) → ∑ i ∈ S, d i ≤ B - A := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    intro A B hAB hin hsep
    rcases S.eq_empty_or_nonempty with h | h
    · subst h; simp only [sum_empty]; linarith
    · obtain ⟨m, hm, hmax⟩ := S.exists_max_image y h
      have q := ih (S.erase m) (erase_ssubset hm) (fun i hi => hd i (mem_of_mem_erase hi)) A (y m) (hin m hm).1 (fun i hi => ?_)
        (fun i hi j hj => hsep i (mem_of_mem_erase hi) j (mem_of_mem_erase hj))
      · rw [← add_sum_erase S d hm]; have := (hin m hm).2; linarith
      · have hi' := mem_of_mem_erase hi
        refine ⟨(hin i hi').1, ?_⟩
        rcases hsep i hi' m hm (ne_of_mem_erase hi) with g | g
        · exact g
        · have := hmax i hi'; have := hd m hm; linarith

omit [Fintype ι] in
/-- pairwise disjoint intervals in [0, 1] that avoid [lo, hi] -/
theorem disj_sum_gap (S : Finset ι) (y d : ι → ℝ) (hd : ∀ i ∈ S, 0 < d i) {lo hi : ℝ} (h0 : 0 ≤ lo) (h1 : hi ≤ 1)
    (hin : ∀ i ∈ S, 0 ≤ y i ∧ y i + d i ≤ 1) (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → y i + d i ≤ y j ∨ y j + d j ≤ y i)
    (hg : ∀ i ∈ S, y i + d i ≤ lo ∨ hi ≤ y i) : ∑ i ∈ S, d i ≤ 1 - (hi - lo) := by
  classical
  rw [← sum_filter_add_sum_filter_not S (fun i => y i + d i ≤ lo) d]
  have a := disj_sum (S.filter fun i => y i + d i ≤ lo) y d (fun i hi => hd i (mem_filter.1 hi).1) 0 lo h0
    (fun i hi => ⟨(hin i (mem_filter.1 hi).1).1, (mem_filter.1 hi).2⟩) (fun i hi j hj => hsep i (mem_filter.1 hi).1 j (mem_filter.1 hj).1)
  have b := disj_sum (S.filter fun i => ¬ y i + d i ≤ lo) y d (fun i hi => hd i (mem_filter.1 hi).1) hi 1 h1
    (fun i hi => ⟨(hg i (mem_filter.1 hi).1).resolve_left (mem_filter.1 hi).2, (hin i (mem_filter.1 hi).1).2⟩)
    (fun i hi j hj => hsep i (mem_filter.1 hi).1 j (mem_filter.1 hj).1)
  linarith

/-- upright squares in the unit square, pairwise without common interior point -/
structure Uprights (x y d : ι → ℝ) : Prop where
  pos : ∀ i, 0 < d i
  x0 : ∀ i, 0 ≤ x i
  x1 : ∀ i, x i + d i ≤ 1
  y0 : ∀ i, 0 ≤ y i
  y1 : ∀ i, y i + d i ≤ 1
  sep : ∀ i j, i ≠ j → (x i + d i ≤ x j ∨ x j + d j ≤ x i) ∨ (y i + d i ≤ y j ∨ y j + d j ≤ y i)

/-- the squares met by the vertical line at t -/
noncomputable def on (x d : ι → ℝ) (t : ℝ) : Finset ι := by classical exact univ.filter fun i => x i ≤ t ∧ t < x i + d i

theorem mem_on {x d : ι → ℝ} {t : ℝ} {i : ι} : i ∈ on x d t ↔ x i ≤ t ∧ t < x i + d i := by unfold on; simp

theorem load_on (x d : ι → ℝ) (t : ℝ) : ∑ i, hit (x i) (d i) t * d i = ∑ i ∈ on x d t, d i := by
  classical
  unfold on hit; rw [sum_filter]; refine sum_congr rfl fun i _ => ?_; split_ifs <;> ring

theorem Uprights.ysep {x y d : ι → ℝ} (H : Uprights x y d) {t : ℝ} : ∀ i ∈ on x d t, ∀ j ∈ on x d t, i ≠ j → y i + d i ≤ y j ∨ y j + d j ≤ y i := by
  intro i hi j hj hij
  rw [mem_on] at hi hj
  rcases H.sep i j hij with (h | h) | h
  · linarith [hi.2, hj.1]
  · linarith [hj.2, hi.1]
  · exact h

/-- **Theorem 3 (stand-in).** If on every vertical line through [a, a + p) the upright squares take at most 1 - p, then the total is at most k. -/
theorem stand_in {k : ℕ} (hk : 0 < k) {x y d : ι → ℝ} (H : Uprights x y d) (hc : Fintype.card ι = k ^ 2) {a p : ℝ} (hp : 0 < p)
    (a0 : 0 ≤ a) (a1 : a + p ≤ 1) (free : ∀ t, a ≤ t → t < a + p → ∑ i ∈ on x d t, d i ≤ 1 - p) : p + ∑ i, d i ≤ k := by
  have := intervals (ι := Option ι) hk (x := fun o => o.elim a x) (d := fun o => o.elim p d)
    (by rintro (_ | i); exacts [a0, H.x0 i]) (by rintro (_ | i); exacts [a1, H.x1 i])
    (by
      intro t
      rw [Fintype.sum_option]
      simp only [Option.elim]
      rw [load_on]
      unfold hit
      split_ifs with h
      · have := free t h.1 h.2; linarith
      · have := disj_sum (on x d t) y d (fun i _ => H.pos i) 0 1 zero_le_one (fun i _ => ⟨H.y0 i, H.y1 i⟩) H.ysep
        linarith)
    (by rw [Fintype.card_option, hc])
  rw [Fintype.sum_option] at this
  simpa using this

/-- the two legs: an entering square cannot reach deeper than h = p (c + s - 1) in both directions -/
theorem legs {p c s r g : ℝ} (hp : 0 < p) (c0 : 0 < c) (s0 : 0 < s) (h1 : c ^ 2 + s ^ 2 = 1) (h : r * c + g * s ≤ p * (s * c)) :
    r ≤ p * (c + s - 1) ∨ g ≤ p * (c + s - 1) := by
  by_contra q; rw [not_or, not_le, not_le] at q
  have a := mul_lt_mul_of_pos_right q.1 c0
  have b := mul_lt_mul_of_pos_right q.2 s0
  have u1 : 1 < c + s := by have := mul_pos c0 s0; nlinarith
  have e : p * (s * c) = p * (((c + s) ^ 2 - 1) / 2) := by congr 1; linarith
  have f : 0 < p * ((c + s - 1) * (c + s - 1)) := mul_pos hp (mul_pos (by linarith) (by linarith))
  linarith

/-- square (x, y, d) does not enter the box, or enters it at the lower left corner -/
def LowerLeft (X Y p c s x y d : ℝ) : Prop :=
  (x + d ≤ X ∨ X + p * (c + s) ≤ x ∨ y + d ≤ Y ∨ Y + p * (c + s) ≤ y) ∨ (x + d - X) * c + (y + d - Y) * s ≤ p * (s * c)

/-- **Theorem 9 (a)**, lower left corner: any number of squares, all entering at this corner. -/
theorem enter_lower_left {k : ℕ} (hk : 0 < k) {x y d : ι → ℝ} (H : Uprights x y d) (hc : Fintype.card ι = k ^ 2) {X Y p c s : ℝ}
    (hp : 0 < p) (c0 : 0 < c) (s0 : 0 < s) (h1 : c ^ 2 + s ^ 2 = 1) (X0 : 0 ≤ X) (X1 : X + p * (c + s) ≤ 1) (Y0 : 0 ≤ Y) (Y1 : Y + p * (c + s) ≤ 1)
    (E : ∀ i, LowerLeft X Y p c s (x i) (y i) (d i)) : p + ∑ i, d i ≤ k := by
  have u1 : 1 < c + s := by have := mul_pos c0 s0; nlinarith
  have hh : 0 < p * (c + s - 1) := mul_pos hp (by linarith)
  refine stand_in hk H hc (a := X + p * (c + s - 1)) hp (by linarith) (by linarith) (fun t t0 t1 => ?_)
  have := disj_sum_gap (on x d t) y d (fun i _ => H.pos i) (lo := Y + p * (c + s - 1)) (hi := Y + p * (c + s)) (by linarith) Y1
    (fun i _ => ⟨H.y0 i, H.y1 i⟩) H.ysep (fun i hi => ?_)
  · linarith
  · rw [mem_on] at hi
    rcases E i with (h | h | h | h) | h
    · linarith [hi.2]
    · linarith [hi.1]
    · left; linarith
    · right; exact h
    · rcases legs hp c0 s0 h1 h with g | g
      · linarith [hi.2]
      · left; linarith
end F10
