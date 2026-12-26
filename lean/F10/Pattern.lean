/- Lemma 22 for squares, and the 3 × 3 pattern. Everything in the unit square, so the constant is 17/6. -/
import F10.ChainAll
import F10.Line
import Mathlib.Data.Fin.Tuple.Sort
namespace F10
open Finset
variable {ι : Type} [Fintype ι]

theorem load_sub {x d : ι → ℝ} (hd : ∀ i, 0 < d i) (hL : Load x d) (S : Finset ι) : Load (fun i : S => x i) (fun i : S => d i) := by
  intro t
  refine le_trans ?_ (hL t)
  have e : ∑ i : S, hit (x i) (d i) t * d i = ∑ i ∈ S, hit (x i) (d i) t * d i := sum_coe_sort S (fun i => hit (x i) (d i) t * d i)
  refine (le_of_eq e).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => mul_nonneg (hit_nonneg _ _ _) (hd i).le)

theorem eight {x d : ι → ℝ} (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i + d i ≤ 1) (hL : Load x d) (S : Finset ι) (hS : S.card = 8) : ∑ i ∈ S, d i ≤ 8 / 3 := by
  have := intervals_c (k := 3) (by norm_num) (fun i : S => hx i) (fun i : S => h1 i) (load_sub hd hL S) (-1) (by rw [Fintype.card_coe, hS]; norm_num)
  rw [sum_coe_sort S d] at this; norm_num at this ⊢; linarith

theorem five {x d : ι → ℝ} (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i + d i ≤ 1) (hL : Load x d) (S : Finset ι) (hS : S.card = 5) : ∑ i ∈ S, d i ≤ 2 := by
  have := intervals (k := 2) (by norm_num) (fun i : S => hx i) (fun i : S => h1 i) (load_sub hd hL S) (by rw [Fintype.card_coe, hS]; norm_num)
  rw [sum_coe_sort S d] at this; norm_num at this ⊢; linarith

/-- **Lemma 22** for intervals: nine intervals in [0, 1] with load at most 1, four of them in a chain, have total at most 17/6. -/
theorem chain_bound (hc : Fintype.card ι = 9) {x d : ι → ℝ} (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i + d i ≤ 1) (hL : Load x d)
    (a0 a1 a2 a3 : ι) (h01 : x a0 + d a0 ≤ x a1) (h12 : x a1 + d a1 ≤ x a2) (h23 : x a2 + d a2 ≤ x a3) : ∑ i, d i ≤ 17 / 6 := by
  classical
  obtain ⟨c, hcdef⟩ : ∃ c : Fin 4 → ι, c = ![a0, a1, a2, a3] := ⟨_, rfl⟩
  have cs : ∀ i j : Fin 4, i < j → x (c i) + d (c i) ≤ x (c j) := by
    have p0 := hd a0; have p1 := hd a1; have p2 := hd a2
    intro i j hij
    rw [hcdef]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  have cinj : Function.Injective c := by
    intro i j e
    rcases lt_trichotomy i j with q | q | q
    · have := cs i j q; rw [e] at this; linarith [hd (c j)]
    · exact q
    · have := cs j i q; rw [e] at this; linarith [hd (c j)]
  obtain ⟨R, hR⟩ : ∃ R : Finset ι, R = (univ.image c)ᶜ := ⟨_, rfl⟩
  have cR : Fintype.card R = 5 := by rw [Fintype.card_coe, hR, card_compl, card_image_of_injective _ cinj, hc]; simp
  let g : Fin 5 ≃ R := (Fintype.equivFinOfCardEq cR).symm
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = Tuple.sort (fun j => x (g j)) := ⟨_, rfl⟩
  have mono : Monotone (fun j => x (g (σ j))) := by rw [hσ]; exact Tuple.monotone_sort (fun j => x (g j))
  obtain ⟨o, ho⟩ : ∃ o : Fin 5 → ι, o = fun j => (g (σ j) : ι) := ⟨_, rfl⟩
  have om : ∀ i j, i ≤ j → x (o i) ≤ x (o j) := by rw [ho]; exact fun i j h => mono h
  have oinj : Function.Injective o := by rw [ho]; exact fun i j e => σ.injective (g.injective (Subtype.ext e))
  have oc : ∀ i j, o j ≠ c i := by
    intro i j e
    have : o j ∈ R := by rw [ho]; exact (g (σ j)).2
    rw [hR, mem_compl] at this; exact this (by rw [e]; exact mem_image_of_mem c (mem_univ i))
  -- the numbering 0, …, 8
  obtain ⟨N, hN⟩ : ∃ N : Fin 9 → ι, N = fun n => if h : n.1 < 4 then c ⟨n.1, h⟩ else o ⟨n.1 - 4, by omega⟩ := ⟨_, rfl⟩
  have Ninj : Function.Injective N := by
    intro m n e
    rw [hN] at e; beta_reduce at e
    split_ifs at e with p q q
    · have := cinj e; simp at this; exact Fin.ext this
    · exact absurd e.symm (oc _ _)
    · exact absurd e (oc _ _)
    · have := oinj e; simp at this; exact Fin.ext (by omega)
  have Nbij : Function.Bijective N := (Fintype.bijective_iff_injective_and_card N).2 ⟨Ninj, by rw [hc]; simp⟩
  obtain ⟨N', hN'⟩ : ∃ N' : ℕ → ι, N' = fun n => if h : n < 9 then N ⟨n, h⟩ else a0 := ⟨_, rfl⟩
  have Nc : ∀ (n : ℕ) (h : n < 4), N' n = c ⟨n, h⟩ := by intro n h; rw [hN', hN]; simp [h, show n < 9 by omega]
  have No : ∀ (n : ℕ) (h : n < 9), 4 ≤ n → N' n = o ⟨n - 4, by omega⟩ := by intro n h h4; rw [hN', hN]; simp [h, show ¬ n < 4 by omega]
  have N'inj : ∀ i ∈ range 9, ∀ j ∈ range 9, N' i = N' j → i = j := by
    intro i hi j hj e; rw [mem_range] at hi hj; rw [hN'] at e; simp only [hi, hj, dite_true] at e; have := Ninj e; simpa using this
  have sumS : ∀ (S : Finset ℕ), S ⊆ range 9 → ∑ i ∈ S, d (N' i) = ∑ i ∈ S.image N', d i := by
    intro S hS; rw [sum_image fun i hi j hj e => N'inj i (hS hi) j (hS hj) e]
  have full : (range 9).image N' = univ := by
    refine eq_univ_of_card _ ?_
    rw [card_image_of_injOn (fun i hi j hj e => N'inj i hi j hj e), hc]; simp
  have tot : ∑ i ∈ range 9, d (N' i) = ∑ i, d i := by rw [sumS _ (Subset.refl _), full]
  -- counts
  obtain ⟨r, hr⟩ : ∃ r : Fin 4 → ℕ, r = fun i => (univ.filter fun j : Fin 5 => x (o j) < x (c i)).card := ⟨_, rfl⟩
  have rm : ∀ i j, i ≤ j → r i ≤ r j := by
    intro i j hij; rw [hr]
    refine card_le_card fun k hk => ?_
    rw [mem_filter] at hk ⊢
    rcases hij.eq_or_lt with e | e
    · rw [← e]; exact hk
    · exact ⟨hk.1, by linarith [cs i j e, hd (c i), hk.2]⟩
  have r5 : ∀ i, r i ≤ 5 := fun i => by rw [hr]; exact (card_le_univ _).trans (by simp)
  have r_le : ∀ (i : Fin 4) (j : Fin 5), r i ≤ j.1 → x (c i) ≤ x (o j) := by
    intro i j h; by_contra q; rw [not_le] at q
    have : (Finset.Iic j).card ≤ r i := by
      rw [hr]; exact card_le_card fun k hk => mem_filter.2 ⟨mem_univ _, lt_of_le_of_lt (om k j (mem_Iic.1 hk)) q⟩
    rw [Fin.card_Iic] at this; omega
  have r_gt : ∀ (i : Fin 4) (j : Fin 5), j.1 < r i → x (o j) ≤ x (c i) := by
    intro i j h; by_contra q; rw [not_le] at q
    have : r i ≤ (Finset.Iio j).card := by
      rw [hr]; refine card_le_card fun k hk => mem_Iio.2 ?_
      by_contra w; rw [not_lt] at w
      have := om j k w; have := (mem_filter.1 hk).2; linarith
    rw [Fin.card_Iio] at this; omega
  obtain ⟨t, ht⟩ := Chain.all (r 0) (r 1) (r 2) (r 3) (rm _ _ (by decide)) (rm _ _ (by decide)) (rm _ _ (by decide)) (r5 3)
  have rl : ∀ (i : ℕ) (h : i < 4) (z : ℕ), [r 0, r 1, r 2, r 3].getD i z = r ⟨i, h⟩ := by
    intro i h z; interval_cases i <;> rfl
  have H : Chain.Sys (fun n => 3 * x (N' n)) (fun n => 3 * d (N' n)) [r 0, r 1, r 2, r 3] := by
    refine ⟨fun i _ => by linarith [h1 (N' i)], fun i _ => by linarith [hx (N' i)], fun i hi => ?_, fun i h4 h8 => ?_, fun i hi => ?_, ?_, ?_, fun i _ => by linarith [hd (N' i)], ?_⟩
    · beta_reduce; rw [Nc i (by omega), Nc (i + 1) (by omega)]
      have := cs ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (by simp [Fin.lt_def]); linarith
    · beta_reduce; rw [No i (by omega) h4, No (i + 1) (by omega) (by omega)]
      have := om ⟨i - 4, by omega⟩ ⟨i + 1 - 4, by omega⟩ (by simp [Fin.le_def]; omega); linarith
    · beta_reduce
      have E := eight hd hx h1 hL (((range 9).erase i).image N') (by
        rw [card_image_of_injOn (fun a ha b hb e => N'inj a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) e), card_erase_of_mem (mem_range.2 hi)]; simp)
      rw [← sumS _ (erase_subset _ _)] at E
      have := add_sum_erase (range 9) (fun j => d (N' j)) (mem_range.2 hi)
      beta_reduce at this
      rw [← mul_sum]; linarith
    · have E := five hd hx h1 hL ((Finset.Ico 4 9).image N') (by
        rw [card_image_of_injOn (fun a ha b hb e => N'inj a (mem_range.2 (mem_Ico.1 ha).2) b (mem_range.2 (mem_Ico.1 hb).2) e)]; simp)
      rw [← sumS _ (fun a ha => mem_range.2 (mem_Ico.1 ha).2)] at E
      have e : ∑ i ∈ Finset.Ico 4 9, d (N' i) = d (N' 4) + d (N' 5) + d (N' 6) + d (N' 7) + d (N' 8) := by
        rw [show Finset.Ico 4 9 = {4, 5, 6, 7, 8} by decide]; simp; ring
      rw [e] at E; linarith
    · intro i hi j hj h
      beta_reduce
      suffices x (N' i) ≤ x (N' j) by linarith
      unfold Chain.leb at h
      by_cases hi4 : i < 4 <;> by_cases hj4 : j < 4
      · simp only [hi4, hj4, ite_true, decide_eq_true_eq] at h
        rcases h.eq_or_lt with e | e
        · rw [e]
        · rw [Nc i hi4, Nc j hj4]; linarith [cs ⟨i, hi4⟩ ⟨j, hj4⟩ (by simpa [Fin.lt_def] using e), hd (c ⟨i, hi4⟩)]
      · simp only [hi4, hj4, ite_true, ite_false, decide_eq_true_eq] at h
        rw [rl i hi4] at h
        rw [Nc i hi4, No j hj (by omega)]; exact r_le _ _ h
      · simp only [hi4, hj4, ite_true, ite_false, decide_eq_true_eq] at h
        rw [rl j hj4] at h
        rw [Nc j hj4, No i hi (by omega)]; exact r_gt _ _ h
      · simp only [hi4, hj4, ite_false, decide_eq_true_eq] at h
        rw [No i hi (by omega), No j hj (by omega)]; exact om _ _ (by simp [Fin.le_def]; omega)
    · intro t S hS hin
      have L := hL (t / 3)
      have : ∑ i ∈ S.image N', d i ≤ ∑ i, hit (x i) (d i) (t / 3) * d i := by
        refine le_trans (le_of_eq (sum_congr rfl fun i hi => ?_)) (sum_le_sum_of_subset_of_nonneg (subset_univ (S.image N')) fun i _ _ => mul_nonneg (hit_nonneg _ _ _) (hd i).le)
        obtain ⟨k, hk, rfl⟩ := mem_image.1 hi
        have := hin k hk; beta_reduce at this
        rw [hit_one ⟨by linarith [this.1], by linarith [this.2]⟩, one_mul]
      rw [← sumS _ hS] at this
      rw [← mul_sum]; linarith
  have fin := Chain.check_ok H t [] [] ⟨fun _ h => absurd h (by simp), fun _ h => absurd h (by simp)⟩ ht
  rw [← mul_sum, tot] at fin; linarith

/-- position in the longest chain that ends at a: 0, 1 or 2 -/
noncomputable def rank (L : ι → ι → Prop) (a : ι) : Fin 3 := by
  classical exact if ∃ b c, L c b ∧ L b a then 2 else if ∃ b, L b a then 1 else 0

theorem rank_lt {L : ι → ι → Prop} (no : ∀ a b c d, L a b → L b c → L c d → False) {a b : ι} (h : L a b) : rank L a < rank L b := by
  classical
  unfold rank
  by_cases h2 : ∃ b c, L c b ∧ L b a
  · obtain ⟨u, v, p, q⟩ := h2; exact (no _ _ _ _ p q h).elim
  · rw [ite_eq_right h2]
    by_cases h1 : ∃ b, L b a
    · obtain ⟨u, p⟩ := h1
      rw [ite_eq_left ⟨u, p⟩, ite_eq_left ⟨a, u, p, h⟩]; decide
    · rw [ite_eq_right h1]
      split_ifs with q1 q2
      · decide
      · decide
      · exact absurd ⟨a, h⟩ q2

/-- **The pattern.** Nine upright squares with total above 17/6 form a 3 × 3 table: e (i, j) is the square in row i (from below) and column j (from the left). -/
theorem pattern (hc : Fintype.card ι = 9) {x y d : ι → ℝ} (U : Uprights x y d) (hS : 17 / 6 < ∑ i, d i) :
    ∃ e : Fin 3 × Fin 3 ≃ ι,
      (∀ i j j', j < j' → x (e (i, j)) + d (e (i, j)) ≤ x (e (i, j'))) ∧
      (∀ i i' j, i < i' → y (e (i, j)) + d (e (i, j)) ≤ y (e (i', j))) ∧
      (∀ i i' j j', i < i' → j < j' → x (e (i, j)) + d (e (i, j)) ≤ x (e (i', j')) ∨ y (e (i, j)) + d (e (i, j)) ≤ y (e (i', j'))) ∧
      (∀ i i' j j', i < i' → j < j' → x (e (i', j)) + d (e (i', j)) ≤ x (e (i, j')) ∨ y (e (i, j')) + d (e (i, j')) ≤ y (e (i', j))) ∧
      (∀ i j j', y (e (i, j)) < y (e (i, j')) + d (e (i, j'))) ∧ (∀ i i' j, x (e (i, j)) < x (e (i', j)) + d (e (i', j))) := by
  classical
  have loadU : ∀ {x y : ι → ℝ}, Uprights x y d → Load x d := by
    intro x y U t
    rw [load_on]
    have := disj_sum (on x d t) y d (fun i _ => U.pos i) 0 1 zero_le_one (fun i _ => ⟨U.y0 i, U.y1 i⟩) U.ysep
    linarith
  obtain ⟨Lx, hLx⟩ : ∃ L : ι → ι → Prop, L = fun a b => x a + d a ≤ x b := ⟨_, rfl⟩
  obtain ⟨Ly, hLy⟩ : ∃ L : ι → ι → Prop, L = fun a b => y a + d a ≤ y b := ⟨_, rfl⟩
  have nox : ∀ a b c d, Lx a b → Lx b c → Lx c d → False := by
    rw [hLx]; intro a b c e h1 h2 h3
    have := chain_bound hc U.pos U.x0 U.x1 (loadU U) a b c e h1 h2 h3; linarith
  have noy : ∀ a b c d, Ly a b → Ly b c → Ly c d → False := by
    rw [hLy]; intro a b c e h1 h2 h3
    have := chain_bound hc U.pos U.y0 U.y1 (loadU U.swap) a b c e h1 h2 h3; linarith
  obtain ⟨f, hf⟩ : ∃ f : ι → Fin 3 × Fin 3, f = fun a => (rank Ly a, rank Lx a) := ⟨_, rfl⟩
  have sep : ∀ a b, a ≠ b → (Lx a b ∨ Lx b a) ∨ (Ly a b ∨ Ly b a) := by rw [hLx, hLy]; exact U.sep
  have finj : Function.Injective f := by
    intro a b e; by_contra ne
    rw [hf] at e; simp only [Prod.mk.injEq] at e
    rcases sep a b ne with (h | h) | (h | h)
    · exact absurd e.2 (rank_lt nox h).ne
    · exact absurd e.2 (rank_lt nox h).ne'
    · exact absurd e.1 (rank_lt noy h).ne
    · exact absurd e.1 (rank_lt noy h).ne'
  have fbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨finj, by rw [hc]; simp⟩
  let e := (Equiv.ofBijective f fbij).symm
  have ry : ∀ p, rank Ly (e p) = p.1 := fun p => by
    have h : f (e p) = p := (Equiv.ofBijective f fbij).apply_symm_apply p
    rw [hf] at h; exact congrArg Prod.fst h
  have rx : ∀ p, rank Lx (e p) = p.2 := fun p => by
    have h : f (e p) = p := (Equiv.ofBijective f fbij).apply_symm_apply p
    rw [hf] at h; exact congrArg Prod.snd h
  have key : ∀ p q : Fin 3 × Fin 3, p ≠ q → (Lx (e p) (e q) ∧ p.2 < q.2 ∨ Lx (e q) (e p) ∧ q.2 < p.2) ∨ (Ly (e p) (e q) ∧ p.1 < q.1 ∨ Ly (e q) (e p) ∧ q.1 < p.1) := by
    intro p q ne
    rcases sep (e p) (e q) (fun h => ne (e.injective h)) with (h | h) | (h | h)
    · have := rank_lt nox h; rw [rx, rx] at this; exact .inl (.inl ⟨h, this⟩)
    · have := rank_lt nox h; rw [rx, rx] at this; exact .inl (.inr ⟨h, this⟩)
    · have := rank_lt noy h; rw [ry, ry] at this; exact .inr (.inl ⟨h, this⟩)
    · have := rank_lt noy h; rw [ry, ry] at this; exact .inr (.inr ⟨h, this⟩)
  have oy : ∀ i j j', y (e (i, j)) < y (e (i, j')) + d (e (i, j')) := by
    intro i j j'; by_contra q; rw [not_lt] at q
    have := rank_lt noy (a := e (i, j')) (b := e (i, j)) (by rw [hLy]; exact q)
    rw [ry, ry] at this; exact lt_irrefl _ this
  have ox : ∀ i i' j, x (e (i, j)) < x (e (i', j)) + d (e (i', j)) := by
    intro i i' j; by_contra q; rw [not_lt] at q
    have := rank_lt nox (a := e (i', j)) (b := e (i, j)) (by rw [hLx]; exact q)
    rw [rx, rx] at this; exact lt_irrefl _ this
  rw [hLx, hLy] at key
  refine ⟨e, fun i j j' h => ?_, fun i i' j h => ?_, fun i i' j j' h h' => ?_, fun i i' j j' h h' => ?_, oy, ox⟩
  · rcases key (i, j) (i, j') (by simp [h.ne]) with (q | q) | (q | q)
    · exact q.1
    · exact absurd (h.trans q.2) (lt_irrefl _)
    · exact absurd q.2 (lt_irrefl _)
    · exact absurd q.2 (lt_irrefl _)
  · rcases key (i, j) (i', j) (by simp [h.ne]) with (q | q) | (q | q)
    · exact absurd q.2 (lt_irrefl _)
    · exact absurd q.2 (lt_irrefl _)
    · exact q.1
    · exact absurd (h.trans q.2) (lt_irrefl _)
  · rcases key (i, j) (i', j') (by simp [h.ne]) with (q | q) | (q | q)
    · exact .inl q.1
    · exact absurd (h'.trans q.2) (lt_irrefl _)
    · exact .inr q.1
    · exact absurd (h.trans q.2) (lt_irrefl _)
  · rcases key (i', j) (i, j') (by simp [h.ne']) with (q | q) | (q | q)
    · exact .inl q.1
    · exact absurd (h'.trans q.2) (lt_irrefl _)
    · exact absurd (h.trans q.2) (lt_irrefl _)
    · exact .inr q.1

#print axioms pattern
end F10
