/- Theorem 1 and 2: intervals with loads. The argument of Baek, Koizumi and Ueoro for upright squares.
The mean over all offsets is replaced by a finite mean over N equally spaced offsets, N large. -/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
namespace F10
open Finset

/-- 1 if t lies in [x, x + d) -/
noncomputable def hit (x d t : ℝ) : ℝ := if x ≤ t ∧ t < x + d then 1 else 0

theorem hit_nonneg (x d t : ℝ) : 0 ≤ hit x d t := by unfold hit; split_ifs <;> norm_num

/-- integers in [A, B) -/
theorem count_int (A B : ℝ) (hA : 0 ≤ A) (Q : ℕ) :
    min B Q - A - 1 ≤ ∑ q ∈ range Q, (if A ≤ (q:ℝ) ∧ (q:ℝ) < B then (1:ℝ) else 0) := by
  induction Q with
  | zero => simp only [range_zero, sum_empty, Nat.cast_zero]; have := min_le_right B (0:ℝ); linarith
  | succ Q ih =>
    rw [sum_range_succ]; push_cast
    split_ifs with h
    · have h1 : min B (Q:ℝ) = Q := min_eq_right h.2.le
      have := min_le_right B ((Q:ℝ) + 1); rw [h1] at ih; linarith
    · rw [not_and_or, not_le, not_lt] at h
      have p : 0 ≤ ∑ q ∈ range Q, (if A ≤ (q:ℝ) ∧ (q:ℝ) < B then (1:ℝ) else 0) := sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
      rcases h with h | h
      · have := min_le_right B ((Q:ℝ) + 1); linarith
      · have h1 : min B (Q:ℝ) = B := min_eq_left h
        have := min_le_left B ((Q:ℝ) + 1); rw [h1] at ih; linarith

theorem sum_blocks (f : ℕ → ℝ) (N k : ℕ) : ∑ q ∈ range (k * N), f q = ∑ j ∈ range k, ∑ l ∈ range N, f (j * N + l) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

/-- number of the points a + j/k, j < k, in [x, x + d) -/
noncomputable def hits (k : ℕ) (x d a : ℝ) : ℝ := ∑ j ∈ range k, hit x d (a + j / k)

/-- the mean number of hits over N offsets -/
theorem mean_hits {k N : ℕ} (hk : 0 < k) (hN : 0 < N) {x d : ℝ} (hx : 0 ≤ x) (h1 : x + d ≤ 1) :
    k * N * d - 1 ≤ ∑ l ∈ range N, hits k x d ((l:ℝ) / (k * N)) := by
  have K : (0:ℝ) < k := by exact_mod_cast hk
  have M : (0:ℝ) < N := by exact_mod_cast hN
  have KN : (0:ℝ) < k * N := mul_pos K M
  have c := count_int (k * N * x) (k * N * (x + d)) (by positivity) (k * N)
  have e : min (k * N * (x + d)) ((k * N : ℕ) : ℝ) = k * N * (x + d) := by
    apply min_eq_left; push_cast; have := mul_le_mul_of_nonneg_left h1 KN.le; linarith
  rw [e, sum_blocks, sum_comm] at c
  have : ∑ l ∈ range N, hits k x d ((l:ℝ) / (k * N)) =
      ∑ l ∈ range N, ∑ j ∈ range k, (if k * N * x ≤ ((j * N + l : ℕ) : ℝ) ∧ ((j * N + l : ℕ) : ℝ) < k * N * (x + d) then (1:ℝ) else 0) := by
    refine sum_congr rfl fun l _ => sum_congr rfl fun j _ => ?_
    unfold hit
    have e : (l:ℝ) / (k * N) + j / k = ((j * N + l : ℕ) : ℝ) / (k * N) := by push_cast; field_simp; ring
    rw [e]
    refine if_congr (and_congr ?_ ?_) rfl rfl
    · rw [le_div_iff₀ KN, mul_comm x]
    · rw [div_lt_iff₀ KN, mul_comm (x + d)]
  rw [this]; linarith

/-- the basic inequality for one interval -/
theorem slack {k : ℕ} (hk : 0 < k) {x d a : ℝ} (hx : 0 ≤ x) (h1 : x + d ≤ 1) (a0 : 0 ≤ a) (a1 : a < 1 / k) :
    d ≤ hits k x d a * d - (hits k x d a - 1) / k := by
  have K : (0:ℝ) < k := by exact_mod_cast hk
  suffices h : 0 ≤ (hits k x d a - 1) * (d - 1 / k) by
    have e : (hits k x d a - 1) * (d - 1 / k) = hits k x d a * d - d - (hits k x d a - 1) / k := by ring
    linarith
  rcases le_total d (1 / k) with h | h
  · -- at most one hit
    refine mul_nonneg_of_nonpos_of_nonpos ?_ (by linarith)
    have : hits k x d a ≤ 1 := by
      by_cases ex : ∃ j ∈ range k, x ≤ a + (j:ℝ) / k ∧ a + (j:ℝ) / k < x + d
      · obtain ⟨j, hj, h2, h3⟩ := ex
        unfold hits
        rw [sum_eq_single_of_mem j hj]
        · unfold hit; split_ifs <;> norm_num
        · intro i _ hij
          unfold hit; rw [ite_eq_right]
          rintro ⟨h4, h5⟩
          rcases lt_or_gt_of_ne hij with q | q
          · have : (i:ℝ) + 1 ≤ j := by exact_mod_cast q
            have := div_le_div_of_nonneg_right this K.le
            rw [add_div] at this; linarith
          · have : (j:ℝ) + 1 ≤ i := by exact_mod_cast q
            have := div_le_div_of_nonneg_right this K.le
            rw [add_div] at this; linarith
      · unfold hits
        rw [sum_eq_zero]; · norm_num
        intro j hj; unfold hit; rw [ite_eq_right]; exact fun h => ex ⟨j, hj, h⟩
    linarith
  · -- at least one hit
    refine mul_nonneg ?_ (by linarith)
    -- the first j with x ≤ a + j/k
    have : 1 ≤ hits k x d a := by
      obtain ⟨j, hj, h2⟩ : ∃ j ∈ range k, x ≤ a + (j:ℝ) / k ∧ a + (j:ℝ) / k < x + d := by
        have key : ∀ m : ℕ, x ≤ a + (m:ℝ) / k → ∃ j ≤ m, x ≤ a + (j:ℝ) / k ∧ (j = 0 ∨ a + (j:ℝ) / k < x + 1 / k) := by
          intro m; induction m with
          | zero => intro h; exact ⟨0, le_rfl, h, .inl rfl⟩
          | succ m ih =>
            intro h
            rcases le_or_gt x (a + (m:ℝ) / k) with g | g
            · obtain ⟨j, h3, h4⟩ := ih g; exact ⟨j, by omega, h4⟩
            · refine ⟨m + 1, le_rfl, h, .inr ?_⟩
              push_cast; rw [add_div]; linarith
        obtain ⟨j, _, h3, h4⟩ := key k (by rw [div_self K.ne']; linarith)
        have h5 : a + (j:ℝ) / k < x + d := by
          rcases h4 with h4 | h4
          · subst h4; simp only [Nat.cast_zero, zero_div, add_zero]; linarith
          · linarith
        refine ⟨j, ?_, h3, h5⟩
        rw [mem_range]; by_contra g; rw [not_lt] at g
        have : (k:ℝ) ≤ j := by exact_mod_cast g
        have := div_le_div_of_nonneg_right this K.le
        rw [div_self K.ne'] at this; linarith
      unfold hits
      have := single_le_sum (f := fun j : ℕ => hit x d (a + (j:ℝ) / k)) (fun i _ => hit_nonneg _ _ _) hj
      refine le_trans ?_ this
      show 1 ≤ hit x d (a + (j:ℝ) / k)
      unfold hit; rw [ite_eq_left h2]
    linarith

variable {ι : Type} [Fintype ι]

/-- every point carries load at most 1 -/
def Load (x d : ι → ℝ) : Prop := ∀ t, ∑ i, hit (x i) (d i) t * d i ≤ 1

/-- inequality (1) of `PROOFS.md` -/
theorem ineq1 {k : ℕ} (hk : 0 < k) {x d : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i + d i ≤ 1) (hL : Load x d)
    {a : ℝ} (a0 : 0 ≤ a) (a1 : a < 1 / k) : ∑ i, d i ≤ k - (∑ i, hits k (x i) (d i) a - Fintype.card ι) / k := by
  have K : (0:ℝ) < k := by exact_mod_cast hk
  have s1 : ∑ i, d i ≤ ∑ i, (hits k (x i) (d i) a * d i - (hits k (x i) (d i) a - 1) / k) := sum_le_sum fun i _ => slack hk (hx i) (h1 i) a0 a1
  have s2 : ∑ i, hits k (x i) (d i) a * d i ≤ k := by
    have : ∑ i, hits k (x i) (d i) a * d i = ∑ j ∈ range k, ∑ i, hit (x i) (d i) (a + (j:ℝ) / k) * d i := by
      rw [sum_comm]; refine sum_congr rfl fun i _ => ?_; unfold hits; rw [sum_mul]
    rw [this]
    have := sum_le_sum (s := range k) fun j _ => hL (a + (j:ℝ) / k)
    simpa using this
  have s3 : ∑ i, (hits k (x i) (d i) a - 1) / (k:ℝ) = (∑ i, (hits k (x i) (d i) a - 1)) / k := by simp only [div_eq_mul_inv, sum_mul]
  rw [sum_sub_distrib, s3, sum_sub_distrib] at s1
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at s1
  linarith

/-- an offset with at least the mean number of hits -/
theorem good_offset {k : ℕ} (hk : 0 < k) {x d : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i + d i ≤ 1) (m : ℤ) (hm : (m:ℝ) < k * ∑ i, d i) :
    ∃ a : ℝ, 0 ≤ a ∧ a < 1 / k ∧ (m:ℝ) + 1 ≤ ∑ i, hits k (x i) (d i) a := by
  by_contra hno
  push Not at hno
  have K : (0:ℝ) < k := by exact_mod_cast hk
  -- the number of hits is an integer
  have hint : ∀ a, ∃ z : ℤ, ∑ i, hits k (x i) (d i) a = z := by
    intro a
    refine ⟨∑ i, ∑ j ∈ range k, (if x i ≤ a + (j:ℝ) / k ∧ a + (j:ℝ) / k < x i + d i then 1 else 0), ?_⟩
    push_cast; rfl
  obtain ⟨N, hN⟩ := exists_nat_gt ((Fintype.card ι : ℝ) / (k * ∑ i, d i - m))
  have g : 0 < k * ∑ i, d i - m := by linarith
  have N0 : 0 < N := by
    have : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
    exact_mod_cast this
  have M : (0:ℝ) < N := by exact_mod_cast N0
  have up : ∑ l ∈ range N, ∑ i, hits k (x i) (d i) ((l:ℝ) / (k * N)) ≤ N * m := by
    have : ∀ l ∈ range N, ∑ i, hits k (x i) (d i) ((l:ℝ) / (k * N)) ≤ m := by
      intro l hl
      have q := hno ((l:ℝ) / (k * N)) (by positivity) (by
        rw [div_lt_div_iff₀ (by positivity) K]
        have : (l:ℝ) < N := by exact_mod_cast mem_range.1 hl
        have := mul_lt_mul_of_pos_right this K; linarith)
      obtain ⟨z, hz⟩ := hint ((l:ℝ) / (k * N))
      rw [hz] at q ⊢
      have : z < m + 1 := by exact_mod_cast q
      exact_mod_cast Int.lt_add_one_iff.1 this
    have := sum_le_sum this; simpa using this
  have lo : k * N * ∑ i, d i - Fintype.card ι ≤ ∑ l ∈ range N, ∑ i, hits k (x i) (d i) ((l:ℝ) / (k * N)) := by
    rw [sum_comm]
    have := sum_le_sum (s := univ) fun i (_ : i ∈ univ) => mean_hits hk N0 (hx i) (h1 i)
    rw [sum_sub_distrib, ← mul_sum] at this
    simpa using this
  rw [div_lt_iff₀ g] at hN
  linarith

/-- **Theorem 2.** k² + 2c + 1 intervals: total at most k + c/k. -/
theorem intervals_c {k : ℕ} (hk : 0 < k) {x d : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i + d i ≤ 1) (hL : Load x d)
    (c : ℤ) (hc : (Fintype.card ι : ℤ) = k ^ 2 + 2 * c + 1) : ∑ i, d i ≤ k + c / k := by
  have K : (0:ℝ) < k := by exact_mod_cast hk
  by_contra h; rw [not_le] at h
  have h2 : (((k:ℤ) ^ 2 + c : ℤ) : ℝ) < k * ∑ i, d i := by
    have := mul_lt_mul_of_pos_left h K
    have e : (k:ℝ) * (k + c / k) = k ^ 2 + c := by field_simp
    push_cast; linarith
  obtain ⟨a, a0, a1, ha⟩ := good_offset hk hx h1 _ h2
  have b := ineq1 hk hx h1 hL a0 a1
  have hc' : (Fintype.card ι : ℝ) = k ^ 2 + 2 * c + 1 := by exact_mod_cast hc
  push_cast at ha
  have : -(c:ℝ) / k ≤ (∑ i, hits k (x i) (d i) a - Fintype.card ι) / k := div_le_div_of_nonneg_right (by linarith) K.le
  rw [neg_div] at this; linarith

/-- **Theorem 1.** k² + 1 intervals: total at most k. -/
theorem intervals {k : ℕ} (hk : 0 < k) {x d : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i + d i ≤ 1) (hL : Load x d)
    (hc : Fintype.card ι = k ^ 2 + 1) : ∑ i, d i ≤ k := by
  have := intervals_c hk hx h1 hL 0 (by rw [hc]; push_cast; ring)
  simpa using this

#print axioms intervals
end F10
