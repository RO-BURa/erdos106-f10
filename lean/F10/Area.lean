/- Areas of upright squares and of the upright box of P, by counting equally spaced vertical lines. No measure theory. -/
import F10.Chord
namespace F10
open Finset
variable {ι : Type}

/-- length of the common part of [x, x + d] and [X, X + w] -/
noncomputable def ov (x d X w : ℝ) : ℝ := max 0 (min (x + d) (X + w) - max x X)

theorem ov_nonneg (x d X w : ℝ) : 0 ≤ ov x d X w := le_max_left _ _

/-- one line: disjoint intervals in [0, 1] and the interval [lo, hi] -/
theorem line_area (S : Finset ι) (y d : ι → ℝ) (hd : ∀ i ∈ S, 0 < d i) {lo w : ℝ} (h0 : 0 ≤ lo) (hw : 0 ≤ w) (h1 : lo + w ≤ 1)
    (hin : ∀ i ∈ S, 0 ≤ y i ∧ y i + d i ≤ 1) (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → y i + d i ≤ y j ∨ y j + d j ≤ y i) :
    ∑ i ∈ S, d i + w ≤ 1 + ∑ i ∈ S, ov (y i) (d i) lo w := by
  classical
  have a : ∑ i ∈ S, max 0 (min (y i + d i) lo - y i) ≤ lo := by
    have e : ∑ i ∈ S.filter (fun i => y i < lo), max 0 (min (y i + d i) lo - y i) = ∑ i ∈ S, max 0 (min (y i + d i) lo - y i) := by
      refine sum_subset (filter_subset _ _) fun i hi hn => ?_
      have : lo ≤ y i := by by_contra h; exact hn (mem_filter.2 ⟨hi, not_le.1 h⟩)
      exact max_eq_left (by have := min_le_right (y i + d i) lo; linarith)
    rw [← e]
    have key : ∀ i ∈ S.filter (fun i => y i < lo), 0 < min (y i + d i) lo - y i := by
      intro i hi; rw [mem_filter] at hi; have := hd i hi.1
      have := lt_min (show y i < y i + d i by linarith) hi.2; linarith
    have := disj_sum (S.filter (fun i => y i < lo)) y (fun i => max 0 (min (y i + d i) lo - y i)) (fun i hi => lt_max_of_lt_right (key i hi)) 0 lo h0
      (fun i hi => ⟨(hin i (mem_filter.1 hi).1).1, by beta_reduce; rw [max_eq_right (key i hi).le]; have := min_le_right (y i + d i) lo; linarith⟩)
      (fun i hi j hj hij => by
        beta_reduce; rw [max_eq_right (key i hi).le, max_eq_right (key j hj).le]
        have q1 := min_le_left (y i + d i) lo; have q2 := min_le_left (y j + d j) lo
        exact (hsep i (mem_filter.1 hi).1 j (mem_filter.1 hj).1 hij).imp (fun h => by linarith) (fun h => by linarith))
    linarith
  have b : ∑ i ∈ S, max 0 (y i + d i - max (y i) (lo + w)) ≤ 1 - (lo + w) := by
    have e : ∑ i ∈ S.filter (fun i => lo + w < y i + d i), max 0 (y i + d i - max (y i) (lo + w)) = ∑ i ∈ S, max 0 (y i + d i - max (y i) (lo + w)) := by
      refine sum_subset (filter_subset _ _) fun i hi hn => ?_
      have : y i + d i ≤ lo + w := by by_contra h; exact hn (mem_filter.2 ⟨hi, not_le.1 h⟩)
      exact max_eq_left (by have := le_max_right (y i) (lo + w); linarith)
    rw [← e]
    have key : ∀ i ∈ S.filter (fun i => lo + w < y i + d i), 0 < y i + d i - max (y i) (lo + w) := by
      intro i hi; rw [mem_filter] at hi; have := hd i hi.1
      have := max_lt (show y i < y i + d i by linarith) hi.2; linarith
    exact disj_sum (S.filter (fun i => lo + w < y i + d i)) (fun i => max (y i) (lo + w)) (fun i => max 0 (y i + d i - max (y i) (lo + w)))
      (fun i hi => lt_max_of_lt_right (key i hi)) (lo + w) 1 h1
      (fun i hi => ⟨le_max_right _ _, by beta_reduce; rw [max_eq_right (key i hi).le]; have := (hin i (mem_filter.1 hi).1).2; linarith⟩)
      (fun i hi j hj hij => by
        beta_reduce; rw [max_eq_right (key i hi).le, max_eq_right (key j hj).le]
        have q1 := le_max_left (y i) (lo + w); have q2 := le_max_left (y j) (lo + w)
        exact (hsep i (mem_filter.1 hi).1 j (mem_filter.1 hj).1 hij).imp (fun h => by linarith) (fun h => by linarith))
  have c : ∑ i ∈ S, d i ≤ ∑ i ∈ S, (max 0 (min (y i + d i) lo - y i) + max 0 (y i + d i - max (y i) (lo + w)) + ov (y i) (d i) lo w) := by
    refine sum_le_sum fun i hi => ?_
    have := hd i hi
    unfold ov
    have u1 := le_max_left 0 (min (y i + d i) lo - y i); have u2 := le_max_right 0 (min (y i + d i) lo - y i)
    have v1 := le_max_left 0 (y i + d i - max (y i) (lo + w)); have v2 := le_max_right 0 (y i + d i - max (y i) (lo + w))
    have w1 := le_max_left 0 (min (y i + d i) (lo + w) - max (y i) lo); have w2 := le_max_right 0 (min (y i + d i) (lo + w) - max (y i) lo)
    generalize max 0 (min (y i + d i) lo - y i) = A at *
    generalize max 0 (y i + d i - max (y i) (lo + w)) = B at *
    generalize max 0 (min (y i + d i) (lo + w) - max (y i) lo) = C at *
    rcases min_cases (y i + d i) lo with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases max_cases (y i) (lo + w) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
      rcases min_cases (y i + d i) (lo + w) with ⟨e3, _⟩ | ⟨e3, _⟩ <;> rcases max_cases (y i) lo with ⟨e4, _⟩ | ⟨e4, _⟩ <;>
      rw [e1] at u2 <;> rw [e2] at v2 <;> rw [e3, e4] at w2 <;> linarith
  rw [sum_add_distrib, sum_add_distrib] at c
  linarith

/-- number of the points q / Q, q < Q, in [x, x + d) -/
theorem hit_sum {Q : ℕ} (hQ : 0 < Q) {x d : ℝ} (hx : 0 ≤ x) (h1 : x + d ≤ 1) : Q * d - 1 ≤ ∑ q ∈ range Q, hit x d ((q:ℝ) / Q) := by
  have := mean_hits (k := 1) (N := Q) one_pos hQ hx h1
  simpa [hits] using this

theorem hit_sum' {Q : ℕ} (hQ : 0 < Q) {x d : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) (h1 : x + d ≤ 1) : ∑ q ∈ range Q, hit x d ((q:ℝ) / Q) ≤ Q * d + 2 := by
  have Q0 : (0:ℝ) < Q := by exact_mod_cast hQ
  have a := hit_sum hQ (x := 0) (d := x) le_rfl (by linarith)
  have b := hit_sum hQ (x := x + d) (d := 1 - x - d) (by linarith) (by linarith)
  have c : ∑ q ∈ range Q, (hit 0 x ((q:ℝ) / Q) + hit x d ((q:ℝ) / Q) + hit (x + d) (1 - x - d) ((q:ℝ) / Q)) ≤ ∑ q ∈ range Q, (1:ℝ) := by
    refine sum_le_sum fun q _ => ?_
    unfold hit
    split_ifs with h1 h2 h3 h3 h2 h3 h3 <;> first | (exfalso; linarith [h1.2, h2.1]) | (exfalso; linarith [h1.2, h3.1]) | (exfalso; linarith [h2.2, h3.1]) | norm_num
  rw [sum_add_distrib, sum_add_distrib] at c
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at c
  linarith

variable [Fintype ι] {x y d : ι → ℝ}

/-- **Areas.** The squares and the box [X, X + w] × [Y, Y + w] in the unit square: the areas add up to at most 1 plus the common parts with the box. -/
theorem Uprights.area (H : Uprights x y d) {X Y w : ℝ} (hw : 0 ≤ w) (X0 : 0 ≤ X) (X1 : X + w ≤ 1) (Y0 : 0 ≤ Y) (Y1 : Y + w ≤ 1) :
    ∑ i, d i ^ 2 + w ^ 2 ≤ 1 + ∑ i, ov (x i) (d i) X w * ov (y i) (d i) Y w := by
  have line : ∀ t, ∑ i, hit (x i) (d i) t * d i + hit X w t * w ≤ 1 + ∑ i, (hit (x i) (d i) t * hit X w t) * ov (y i) (d i) Y w := by
    intro t
    by_cases h : X ≤ t ∧ t < X + w
    · have e : hit X w t = 1 := by unfold hit; rw [ite_eq_left h]
      have := line_area (on x d t) y d (fun i _ => H.pos i) Y0 hw Y1 (fun i _ => ⟨H.y0 i, H.y1 i⟩) H.ysep
      have e2 : ∑ i, (hit (x i) (d i) t * 1) * ov (y i) (d i) Y w = ∑ i ∈ on x d t, ov (y i) (d i) Y w := by
        classical
        unfold on hit; rw [sum_filter]; refine sum_congr rfl fun i _ => ?_; split_ifs <;> ring
      rw [e, load_on, e2]; linarith
    · have e : hit X w t = 0 := by unfold hit; rw [ite_eq_right h]
      have := disj_sum (on x d t) y d (fun i _ => H.pos i) 0 1 zero_le_one (fun i _ => ⟨H.y0 i, H.y1 i⟩) H.ysep
      rw [e, load_on]; simp only [mul_zero, zero_mul, sum_const_zero]; linarith
  by_contra hcon; rw [not_le] at hcon
  have hh : 0 < ∑ i, d i ^ 2 + w ^ 2 - (1 + ∑ i, ov (x i) (d i) X w * ov (y i) (d i) Y w) := by linarith
  obtain ⟨Q, hQ⟩ := exists_nat_gt ((∑ i, d i + w + 2 * ∑ i, ov (y i) (d i) Y w) / (∑ i, d i ^ 2 + w ^ 2 - (1 + ∑ i, ov (x i) (d i) X w * ov (y i) (d i) Y w)))
  have num : 0 ≤ ∑ i, d i + w + 2 * ∑ i, ov (y i) (d i) Y w := by
    have := sum_nonneg fun i (_ : i ∈ univ) => (H.pos i).le; have := sum_nonneg fun i (_ : i ∈ univ) => ov_nonneg (y i) (d i) Y w; linarith
  have M : (0:ℝ) < Q := lt_of_le_of_lt (div_nonneg num hh.le) hQ
  have Q0 : 0 < Q := by exact_mod_cast M
  rw [div_lt_iff₀ hh] at hQ
  have s := sum_le_sum fun q (_ : q ∈ range Q) => line ((q:ℝ) / Q)
  rw [sum_add_distrib, sum_add_distrib, sum_comm, sum_comm (s := range Q) (t := univ)] at s
  have l1 : Q * ∑ i, d i ^ 2 - ∑ i, d i ≤ ∑ i, ∑ q ∈ range Q, hit (x i) (d i) ((q:ℝ) / Q) * d i := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_mul]
    have := mul_le_mul_of_nonneg_right (hit_sum Q0 (H.x0 i) (H.x1 i)) (H.pos i).le; linarith
  have l2 : Q * w ^ 2 - w ≤ ∑ q ∈ range Q, hit X w ((q:ℝ) / Q) * w := by
    rw [← sum_mul]; have := mul_le_mul_of_nonneg_right (hit_sum Q0 X0 X1) hw; linarith
  have l3 : ∑ i, ∑ q ∈ range Q, (hit (x i) (d i) ((q:ℝ) / Q) * hit X w ((q:ℝ) / Q)) * ov (y i) (d i) Y w
      ≤ Q * ∑ i, ov (x i) (d i) X w * ov (y i) (d i) Y w + 2 * ∑ i, ov (y i) (d i) Y w := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_mul]
    have : ∑ q ∈ range Q, hit (x i) (d i) ((q:ℝ) / Q) * hit X w ((q:ℝ) / Q) ≤ Q * ov (x i) (d i) X w + 2 := by
      have e : ∀ t, hit (x i) (d i) t * hit X w t ≤ hit (max (x i) X) (ov (x i) (d i) X w) t := by
        intro t; unfold hit
        split_ifs with h1 h2 h3 h3 <;> try norm_num
        apply h3
        refine ⟨max_le h1.1 h2.1, ?_⟩
        have := lt_min h1.2 h2.2
        have := le_max_right 0 (min (x i + d i) (X + w) - max (x i) X)
        unfold ov; linarith
      refine (sum_le_sum fun q _ => e _).trans (hit_sum' Q0 (le_max_of_le_right X0) (ov_nonneg _ _ _ _) ?_)
      unfold ov
      rcases max_cases 0 (min (x i + d i) (X + w) - max (x i) X) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · have := max_le (show x i ≤ 1 by linarith [H.x1 i, H.pos i]) (show X ≤ 1 by linarith); linarith
      · have := min_le_right (x i + d i) (X + w); linarith
    have := mul_le_mul_of_nonneg_right this (ov_nonneg (y i) (d i) Y w); linarith
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at s
  linarith
end F10
