/- Several tilted squares among upright ones: the area inequality with the free corners of one box. -/
import F10.Line
import F10.Best
namespace F10
open Finset
variable {ι κ : Type}

/-- Upright squares (centres (x i, y i), sides d i) and tilted squares (centres (a l, b l), sides p l, directions (c l, s l) with c, s > 0).
All squares are open, lie in the unit square, and no two have a common point. -/
structure Tilted (x y d : ι → ℝ) (a b p c s : κ → ℝ) : Prop where
  hd : ∀ i, 0 < d i
  hp : ∀ l, 0 < p l
  hc : ∀ l, 0 < c l
  hs : ∀ l, 0 < s l
  unit : ∀ l, c l ^ 2 + s l ^ 2 = 1
  inside : ∀ i, ∀ q ∈ openSquare (x i) (y i) (d i) 1 0, 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1
  insideT : ∀ l, ∀ q ∈ openSquare (a l) (b l) (p l) (c l) (s l), 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1
  disj : ∀ i j, i ≠ j → Disjoint (openSquare (x i) (y i) (d i) 1 0) (openSquare (x j) (y j) (d j) 1 0)
  disjT : ∀ l m, l ≠ m → Disjoint (openSquare (a l) (b l) (p l) (c l) (s l)) (openSquare (a m) (b m) (p m) (c m) (s m))
  disjX : ∀ i l, Disjoint (openSquare (x i) (y i) (d i) 1 0) (openSquare (a l) (b l) (p l) (c l) (s l))

variable {x y d : ι → ℝ} {a b p c s : κ → ℝ}

theorem Tilted.one (H : Tilted x y d a b p c s) (l : κ) : OneTilted x y d (a l) (b l) (p l) (c l) (s l) :=
  ⟨H.hp l, H.hc l, H.hs l, H.unit l, H.hd, H.insideT l, H.inside, H.disj, fun i => H.disjX i l⟩

theorem ov_mono {u d X w X' w' : ℝ} (h1 : X' ≤ X) (h2 : X + w ≤ X' + w') : ov u d X w ≤ ov u d X' w' := by
  unfold ov
  exact max_le_max le_rfl (sub_le_sub (min_le_min le_rfl h2) (max_le_max le_rfl h1))

variable [Fintype ι] [Fintype κ]

set_option maxHeartbeats 2000000 in
/-- one vertical line, not through the left side of an upright square: all sections and an interval [lo, lo + W] -/
theorem Tilted.line (H : Tilted x y d a b p c s) (j : κ) {t lo W : ℝ} (ht : ∀ i, t ≠ x i - d i / 2) (l0 : 0 ≤ lo) (W0 : 0 ≤ W) (l1 : lo + W ≤ 1) :
    ∑ i, d i * hit (x i - d i / 2) (d i) t + ∑ l, chord (p l) (c l) (s l) (t - (a l - p l * (c l + s l) / 2)) + W ≤
      1 + chord (p j) (c j) (s j) (t - (a j - p j * (c j + s j) / 2)) +
      ∑ i, (hit (x i - d i / 2) (d i) t) * ov (y i - d i / 2) (d i) lo W +
      ∑ l, (open Classical in if l ≠ j ∧ 0 < t - (a l - p l * (c l + s l) / 2) ∧ t - (a l - p l * (c l + s l) / 2) < p l * (c l + s l) then
        ov (b l - p l * (c l + s l) / 2 + low (p l) (c l) (s l) (t - (a l - p l * (c l + s l) / 2)))
          (high (p l) (c l) (s l) (t - (a l - p l * (c l + s l) / 2)) - low (p l) (c l) (s l) (t - (a l - p l * (c l + s l) / 2))) lo W else 0) := by
  classical
  have X : ∀ l, _ := fun l => bounds (H.hp l) (H.unit l) (H.hc l).le (H.hs l).le (H.insideT l)
  have U : ∀ i, _ := fun i => bounds (H.hd i) (show (1:ℝ) ^ 2 + 0 ^ 2 = 1 by norm_num) zero_le_one le_rfl (H.inside i)
  obtain ⟨al, hal⟩ : ∃ al : κ → ℝ, al = fun l => t - (a l - p l * (c l + s l) / 2) := ⟨_, rfl⟩
  have hal' : ∀ l, t - (a l - p l * (c l + s l) / 2) = al l := fun l => by rw [hal]
  simp only [hal']
  obtain ⟨S, hS⟩ : ∃ S : Finset (ι ⊕ κ), S = univ.filter (Sum.elim (fun i => x i - d i / 2 < t ∧ t < x i - d i / 2 + d i) (fun l => l ≠ j ∧ 0 < al l ∧ al l < p l * (c l + s l))) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ι ⊕ κ → ℝ, Y = Sum.elim (fun i => y i - d i / 2) (fun l => b l - p l * (c l + s l) / 2 + low (p l) (c l) (s l) (al l)) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ι ⊕ κ → ℝ, D = Sum.elim d (fun l => high (p l) (c l) (s l) (al l) - low (p l) (c l) (s l) (al l)) := ⟨_, rfl⟩
  have ml : ∀ i, Sum.inl i ∈ S ↔ x i - d i / 2 < t ∧ t < x i - d i / 2 + d i := fun i => by rw [hS]; simp
  have mr : ∀ l, Sum.inr l ∈ S ↔ l ≠ j ∧ 0 < al l ∧ al l < p l * (c l + s l) := fun l => by rw [hS]; simp
  have Yl : ∀ i, Y (.inl i) = y i - d i / 2 := fun i => by rw [hY]; rfl
  have Yr : ∀ l, Y (.inr l) = b l - p l * (c l + s l) / 2 + low (p l) (c l) (s l) (al l) := fun l => by rw [hY]; rfl
  have Dl : ∀ i, D (.inl i) = d i := fun i => by rw [hD]; rfl
  have Dr : ∀ l, D (.inr l) = high (p l) (c l) (s l) (al l) - low (p l) (c l) (s l) (al l) := fun l => by rw [hD]; rfl
  -- points of the sections
  have pl : ∀ i, .inl i ∈ S → ∀ z, Y (.inl i) < z → z < Y (.inl i) + D (.inl i) → (t, z) ∈ openSquare (x i) (y i) (d i) 1 0 := by
    intro i hi z z1 z2
    rw [ml] at hi; rw [Yl] at z1 z2; rw [Dl] at z2
    exact mem_upright.2 ⟨⟨hi.1, by simp only; linarith [hi.2]⟩, z1, by simp only; linarith⟩
  have pr : ∀ l, .inr l ∈ S → ∀ z, Y (.inr l) < z → z < Y (.inr l) + D (.inr l) → (t, z) ∈ openSquare (a l) (b l) (p l) (c l) (s l) := by
    intro l _ z z1 z2
    rw [Yr] at z1 z2; rw [Dr] at z2
    exact mem_P (H.unit l) (H.hc l) (H.hs l) (by rw [hal']; linarith) (by rw [hal']; linarith)
  have Dpos : ∀ i ∈ S, 0 < D i := by
    rintro (i | l) hi
    · rw [Dl]; exact H.hd i
    · rw [Dr]; rw [mr] at hi; linarith [low_lt_high (H.hp l) (H.hc l) (H.hs l) hi.2.1 hi.2.2]
  have main := line_area S Y D Dpos l0 W0 l1
    (by
      rintro (i | l) hi
      · rw [Yl, Dl]; constructor <;> linarith [(U i).2.2.1, (U i).2.2.2]
      · rw [Yr, Dr]
        have := low_nonneg (p := p l) (H.hc l) (H.hs l) (al l); have := high_le (p := p l) (H.hc l) (H.hs l) (al l)
        constructor <;> linarith [(X l).2.2.1, (X l).2.2.2])
    (by
      intro i hi j' hj hij
      rcases overlap (show Y i < Y i + D i by linarith [Dpos i hi]) (show Y j' < Y j' + D j' by linarith [Dpos j' hj]) with g | ⟨z, z1, z2, z3, z4⟩
      · exact g
      · exfalso
        rcases i with i | l <;> rcases j' with i' | l'
        · exact Set.disjoint_left.1 (H.disj i i' (fun e => hij (by rw [e]))) (pl i hi z z1 z2) (pl i' hj z z3 z4)
        · exact Set.disjoint_left.1 (H.disjX i l') (pl i hi z z1 z2) (pr l' hj z z3 z4)
        · exact Set.disjoint_left.1 (H.disjX i' l) (pl i' hj z z3 z4) (pr l hi z z1 z2)
        · exact Set.disjoint_left.1 (H.disjT l l' (fun e => hij (by rw [e]))) (pr l hi z z1 z2) (pr l' hj z z3 z4))
  rw [hS, sum_filter, sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type] at main
  simp only [Sum.elim_inl, Sum.elim_inr, Yl, Yr, Dl, Dr] at main
  have e1 : ∑ i, d i * hit (x i - d i / 2) (d i) t ≤ ∑ i, (if x i - d i / 2 < t ∧ t < x i - d i / 2 + d i then d i else 0) := by
    refine sum_le_sum fun i _ => ?_
    unfold hit
    split_ifs with h1 h2 h2 <;> first | linarith | skip
    · exact absurd ⟨lt_of_le_of_ne h1.1 (Ne.symm (ht i)), h1.2⟩ h2
  have e2 : ∑ i, (if x i - d i / 2 < t ∧ t < x i - d i / 2 + d i then ov (y i - d i / 2) (d i) lo W else 0) ≤ ∑ i, (hit (x i - d i / 2) (d i) t) * ov (y i - d i / 2) (d i) lo W := by
    refine sum_le_sum fun i _ => ?_
    have := ov_nonneg (y i - d i / 2) (d i) lo W
    unfold hit
    split_ifs with h1 h2 h2 <;> first | linarith | skip
    exact absurd ⟨h1.1.le, h1.2⟩ h2
  have e3 : ∑ l, chord (p l) (c l) (s l) (al l) ≤ chord (p j) (c j) (s j) (al j) +
      ∑ l, (if l ≠ j ∧ 0 < al l ∧ al l < p l * (c l + s l) then high (p l) (c l) (s l) (al l) - low (p l) (c l) (s l) (al l) else 0) := by
    have : chord (p j) (c j) (s j) (al j) = ∑ l, (if l = j then chord (p l) (c l) (s l) (al l) else 0) := by simp
    rw [this, ← sum_add_distrib]
    refine sum_le_sum fun l _ => ?_
    by_cases h : l = j
    · simp [h]
    · by_cases h2 : 0 < al l ∧ al l < p l * (c l + s l)
      · simp only [h, h2, ite_false, zero_add, ne_eq, not_false_eq_true, and_self, ite_true]
        exact chord_le (H.hp l) (H.hc l) (H.hs l) h2.1.le h2.2.le
      · have : chord (p l) (c l) (s l) (al l) = 0 := chord_out (H.hp l) (H.hc l) (H.hs l) (by
          by_contra q; rw [not_or, not_le, not_le] at q; exact h2 q)
        rw [this]; simp [h, h2]
  linarith

set_option maxHeartbeats 2000000 in
/-- **Areas with free corners.** `free` marks corners of the box of P_j whose triangles are not met by the other tilted squares; q i is a corner at which square i enters, if it does. -/
theorem Tilted.area (H : Tilted x y d a b p c s) (j : κ) (free : Bool × Bool → Prop) [DecidablePred free]
    (hf : ∀ e, free e → ∀ l, l ≠ j → Disjoint (openSquare (a l) (b l) (p l) (c l) (s l)) (Tri e (a j) (b j) (p j) (c j) (s j)))
    (q : ι → Bool × Bool) (hq : ∀ i, Outside (a j - p j * (c j + s j) / 2) (b j - p j * (c j + s j) / 2) (p j * (c j + s j)) (x i - d i / 2) (y i - d i / 2) (d i) ∨
      At (q i).1 (q i).2 (a j - p j * (c j + s j) / 2) (b j - p j * (c j + s j) / 2) (p j) (c j) (s j) (x i - d i / 2) (y i - d i / 2) (d i)) :
    ∑ i, d i ^ 2 + ∑ l, p l ^ 2 + ∑ e, (if free e then p j ^ 2 * (c j * s j) / 2 else 0) ≤
      1 + ∑ i, (if free (q i) then ov (x i - d i / 2) (d i) (a j - p j * (c j + s j) / 2) (p j * (c j + s j)) * ov (y i - d i / 2) (d i) (b j - p j * (c j + s j) / 2) (p j * (c j + s j)) else 0) := by
  classical
  have U := (H.one j).uprights
  have B : ∀ l, _ := fun l => bounds (H.hp l) (H.unit l) (H.hc l).le (H.hs l).le (H.insideT l)
  have hpj := H.hp j; have c0 := H.hc j; have s0 := H.hs j
  have w0 : 0 < p j * (c j + s j) := mul_pos hpj (add_pos c0 s0)
  obtain ⟨X, hX⟩ : ∃ X, X = a j - p j * (c j + s j) / 2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = b j - p j * (c j + s j) / 2 := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; exact (B j).1
  have X1 : X + p j * (c j + s j) ≤ 1 := by rw [hX]; linarith [(B j).2.1]
  have Y0 : 0 ≤ Y := by rw [hY]; exact (B j).2.2.1
  have Y1 : Y + p j * (c j + s j) ≤ 1 := by rw [hY]; linarith [(B j).2.2.2]
  rw [← hX, ← hY]
  have hq' := hq
  simp only [← hX, ← hY] at hq'
  -- the two sides as functions of t
  have mL : Mean (fun t => (∑ i, d i * hit (x i - d i / 2) (d i) t + ∑ l, chord (p l) (c l) (s l) (t - (a l - p l * (c l + s l) / 2))) + ∑ e, (if free e then tri e X (p j) (c j) (s j) t else 0))
      ((∑ i, d i * d i + ∑ l, p l ^ 2) + ∑ e, (if free e then p j ^ 2 * (c j * s j) / 2 else 0)) := by
    refine ((Mean.sum univ _ _ fun i _ => (mean_hit (U.x0 i) (H.hd i).le (U.x1 i)).smul (d i)).add
      (Mean.sum univ _ _ fun l _ => mean_chord (H.hp l) (H.hc l) (H.hs l) (H.unit l) (B l).1 (by linarith [(B l).2.1]))).add (Mean.sum univ _ _ fun e _ => ?_)
    by_cases h : free e
    · simp only [h, ite_true]; exact mean_tri e hpj c0 s0 X0 X1
    · simp only [h, ite_false]; exact Mean.const 0
  have mR : Mean (fun t => 1 + ∑ i, (if free (q i) then ov (y i - d i / 2) (d i) Y (p j * (c j + s j)) * hit (max (x i - d i / 2) X) (ov (x i - d i / 2) (d i) X (p j * (c j + s j))) t else 0))
      (1 + ∑ i, (if free (q i) then ov (y i - d i / 2) (d i) Y (p j * (c j + s j)) * ov (x i - d i / 2) (d i) X (p j * (c j + s j)) else 0)) := by
    refine (Mean.const 1).add (Mean.sum univ _ _ fun i _ => ?_)
    by_cases h : free (q i)
    · simp only [h, ite_true]
      refine (mean_hit (le_max_of_le_right X0) (ov_nonneg _ _ _ _) ?_).smul _
      unfold ov
      rcases max_cases 0 (min (x i - d i / 2 + d i) (X + p j * (c j + s j)) - max (x i - d i / 2) X) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · have := max_le (show x i - d i / 2 ≤ 1 by linarith [U.x1 i, H.hd i]) (show X ≤ 1 by linarith); linarith
      · have := min_le_right (x i - d i / 2 + d i) (X + p j * (c j + s j)); linarith
    · simp only [h, ite_false]; exact Mean.const 0
  have fin := mL.le mR ((univ.image fun i => x i - d i / 2) ∪ {X, X + p j * s j, X + p j * c j}) (fun t t0 t1 hE => ?_)
  · refine le_trans (le_of_eq ?_) (fin.trans (le_of_eq ?_))
    · congr 2; exact sum_congr rfl fun i _ => by ring
    · congr 1; refine sum_congr rfl fun i _ => ?_; split_ifs <;> ring
  -- one line
  rw [mem_union, not_or, mem_image, mem_insert, mem_insert, mem_singleton] at hE
  obtain ⟨E1, E2⟩ := hE
  rw [not_or, not_or] at E2
  have ht : ∀ i, t ≠ x i - d i / 2 := fun i e => E1 ⟨i, mem_univ _, e.symm⟩
  have rn : ∀ i, 0 ≤ (if free (q i) then ov (y i - d i / 2) (d i) Y (p j * (c j + s j)) * hit (max (x i - d i / 2) X) (ov (x i - d i / 2) (d i) X (p j * (c j + s j))) t else 0) := by
    intro i; split_ifs; exacts [mul_nonneg (ov_nonneg _ _ _ _) (hit_nonneg _ _ _), le_rfl]
  by_cases inb : 0 < t - X ∧ t - X < p j * (c j + s j)
  swap
  · -- outside the box of P_j
    have out : t < X ∨ X + p j * (c j + s j) ≤ t := by
      by_contra n; rw [not_or, not_lt, not_le] at n
      exact inb ⟨by have := lt_of_le_of_ne n.1 (Ne.symm E2.1); linarith, by linarith⟩
    have L := H.line j (lo := 0) (W := 0) ht le_rfl le_rfl (by norm_num)
    rw [← hX, chord_out hpj c0 s0 (by rcases out with o | o; exacts [.inl (by linarith), .inr (by linarith)])] at L
    have z : ∀ u v : ℝ, ov u v 0 0 = 0 := by
      intro u v; unfold ov
      have := min_le_right (u + v) (0 + 0 : ℝ); have := le_max_right u (0:ℝ)
      exact max_eq_left (by linarith)
    simp only [z, mul_zero, ite_self, sum_const_zero] at L
    have T : ∑ e, (if free e then tri e X (p j) (c j) (s j) t else 0) = 0 := sum_eq_zero fun e _ => by rw [tri_out e hpj c0 s0 out, ite_self]
    have := sum_nonneg fun i (_ : i ∈ univ) => rn i
    beta_reduce; rw [T]; linarith
  · obtain ⟨i0, i1⟩ := inb
    have low0 := low_nonneg (p := p j) c0 s0 (t - X)
    have highw := high_le (p := p j) c0 s0 (t - X)
    have lh := low_lt_high hpj c0 s0 i0 i1
    obtain ⟨lo, hlo⟩ : ∃ lo, lo = Y + (if free (decide (p j * s j < t - X), false) then 0 else low (p j) (c j) (s j) (t - X)) := ⟨_, rfl⟩
    obtain ⟨hi, hhi⟩ : ∃ hi, hi = Y + (if free (decide (p j * c j < t - X), true) then p j * (c j + s j) else high (p j) (c j) (s j) (t - X)) := ⟨_, rfl⟩
    have lo1 : Y ≤ lo := by rw [hlo]; split_ifs <;> linarith
    have lo2 : lo ≤ Y + low (p j) (c j) (s j) (t - X) := by rw [hlo]; split_ifs <;> linarith
    have hi1 : hi ≤ Y + p j * (c j + s j) := by rw [hhi]; split_ifs <;> linarith
    have hi2 : Y + high (p j) (c j) (s j) (t - X) ≤ hi := by rw [hhi]; split_ifs <;> linarith
    have L := H.line j (lo := lo) (W := hi - lo) ht (by linarith) (by linarith) (by linarith)
    rw [← hX] at L
    have T := tri_sum free hpj c0 s0 i0 i1
    have ch := chord_le hpj c0 s0 i0.le i1.le
    -- the other tilted squares do not meet the interval
    have Z : ∀ l, (if l ≠ j ∧ 0 < t - (a l - p l * (c l + s l) / 2) ∧ t - (a l - p l * (c l + s l) / 2) < p l * (c l + s l) then
        ov (b l - p l * (c l + s l) / 2 + low (p l) (c l) (s l) (t - (a l - p l * (c l + s l) / 2)))
          (high (p l) (c l) (s l) (t - (a l - p l * (c l + s l) / 2)) - low (p l) (c l) (s l) (t - (a l - p l * (c l + s l) / 2))) lo (hi - lo) else 0) = 0 := by
      intro l
      split_ifs with h
      swap; · rfl
      obtain ⟨hl, h0, h1⟩ := h
      have ne := low_lt_high (H.hp l) (H.hc l) (H.hs l) h0 h1
      obtain ⟨I0, hI0⟩ : ∃ I0, I0 = b l - p l * (c l + s l) / 2 + low (p l) (c l) (s l) (t - (a l - p l * (c l + s l) / 2)) := ⟨_, rfl⟩
      obtain ⟨I1, hI1⟩ : ∃ I1, I1 = b l - p l * (c l + s l) / 2 + high (p l) (c l) (s l) (t - (a l - p l * (c l + s l) / 2)) := ⟨_, rfl⟩
      have mem : ∀ z, I0 < z → z < I1 → (t, z) ∈ openSquare (a l) (b l) (p l) (c l) (s l) := fun z z0 z1 =>
        mem_P (H.unit l) (H.hc l) (H.hs l) (by linarith) (by linarith)
      have I01 : I0 < I1 := by linarith
      rw [← hI0]
      refine ov_out ?_
      rw [show high (p l) (c l) (s l) (t - (a l - p l * (c l + s l) / 2)) - low (p l) (c l) (s l) (t - (a l - p l * (c l + s l) / 2)) = I1 - I0 by linarith,
        add_sub_cancel, add_sub_cancel]
      rcases overlap I01 (show Y + low (p j) (c j) (s j) (t - X) < Y + high (p j) (c j) (s j) (t - X) by linarith) with (g | g) | ⟨z, z1, z2, z3, z4⟩
      · left
        by_cases f : free (decide (p j * s j < t - X), false)
        · rw [hlo, ite_eq_left f, add_zero]
          rcases low0.eq_or_lt with e | e
          · rw [← e] at g; linarith
          rcases overlap I01 (show Y < Y + low (p j) (c j) (s j) (t - X) by linarith) with (g' | g') | ⟨z, z1, z2, z3, z4⟩
          · exact g'
          · linarith
          · refine (Set.disjoint_left.1 (hf _ f l hl) (mem z z1 z2) ?_).elim
            have := low_tri (x₀ := a j) (y₀ := b j) hpj (H.unit j) c0 s0 (t := t) (z := z) (by rw [← hX]; exact i0) (by rw [← hX]; exact i1) (by rw [← hY]; linarith) (by rw [← hY, ← hX]; linarith)
            rw [← hX] at this; exact this
        · rw [hlo, ite_eq_right f]; exact g
      · right
        by_cases f : free (decide (p j * c j < t - X), true)
        · rw [hhi, ite_eq_left f]
          rcases highw.eq_or_lt with e | e
          · rw [e] at g; exact g
          rcases overlap I01 (show Y + high (p j) (c j) (s j) (t - X) < Y + p j * (c j + s j) by linarith) with (g' | g') | ⟨z, z1, z2, z3, z4⟩
          · linarith
          · exact g'
          · refine (Set.disjoint_left.1 (hf _ f l hl) (mem z z1 z2) ?_).elim
            have := high_tri (x₀ := a j) (y₀ := b j) hpj (H.unit j) c0 s0 (t := t) (z := z) (by rw [← hX]; exact i0) (by rw [← hX]; exact i1) (by rw [← hY]; linarith) (by rw [← hY, ← hX]; linarith)
            rw [← hX] at this; exact this
        · rw [hhi, ite_eq_right f]; exact g
      · refine (Set.disjoint_left.1 (H.disjT l j hl) (mem z z1 z2) ?_).elim
        exact mem_P (H.unit j) c0 s0 (by rw [← hX, ← hY]; linarith) (by rw [← hX, ← hY]; linarith)
    rw [sum_eq_zero fun l _ => Z l, add_zero] at L
    -- the upright squares
    have V : ∑ i, hit (x i - d i / 2) (d i) t * ov (y i - d i / 2) (d i) lo (hi - lo) ≤
        ∑ i, (if free (q i) then ov (y i - d i / 2) (d i) Y (p j * (c j + s j)) * hit (max (x i - d i / 2) X) (ov (x i - d i / 2) (d i) X (p j * (c j + s j))) t else 0) := by
      refine sum_le_sum fun i _ => ?_
      by_cases h : x i - d i / 2 ≤ t ∧ t < x i - d i / 2 + d i
      swap
      · have : hit (x i - d i / 2) (d i) t = 0 := by unfold hit; rw [ite_eq_right h]
        rw [this, zero_mul]; exact rn i
      rw [hit_one h, one_mul]
      have e1 : lo + (hi - lo) = hi := by ring
      have zero : (y i - d i / 2 + d i ≤ lo ∨ hi ≤ y i - d i / 2) → ov (y i - d i / 2) (d i) lo (hi - lo) = 0 := fun h => ov_out (by rw [e1]; exact h)
      rcases hq' i with (o | o | o | o) | o
      · linarith [h.2]
      · linarith [h.1]
      · rw [zero (.inl (by linarith))]; exact rn i
      · rw [zero (.inr (by linarith))]; exact rn i
      by_cases f : free (q i)
      · rw [ite_eq_left f]
        have : hit (max (x i - d i / 2) X) (ov (x i - d i / 2) (d i) X (p j * (c j + s j))) t = 1 := by
          refine hit_one ⟨max_le h.1 (by linarith), ?_⟩
          have := lt_min h.2 (show t < X + p j * (c j + s j) by linarith)
          have := le_max_right 0 (min (x i - d i / 2 + d i) (X + p j * (c j + s j)) - max (x i - d i / 2) X)
          unfold ov; linarith
        rw [this, mul_one]; exact ov_mono lo1 (by linarith)
      · rw [ite_eq_right f]
        refine le_of_eq (zero ?_)
        obtain ⟨e1, e2⟩ := ratios c0 s0 (p j)
        have q1 : ∀ v : ℝ, v * (c j / s j) = v * c j / s j := fun v => by ring
        have q2 : ∀ v : ℝ, v * (s j / c j) = v * s j / c j := fun v => by ring
        generalize hqi : q i = qi at *
        obtain ⟨fx, fy⟩ := qi
        have h1' := h.1; have h2' := h.2
        cases fx <;> cases fy <;> simp only [At, depth, Bool.xor_self, Bool.false_xor, Bool.xor_false, Bool.false_eq_true, ite_false, ite_true] at o
        · left
          have r := mul_lt_mul_of_pos_right (show t - X < x i - d i / 2 + d i - X by linarith) c0
          by_cases g : p j * s j < t - X
          · have := mul_lt_mul_of_pos_right g c0
            have : y i - d i / 2 + d i - Y < 0 := by
              by_contra n; rw [not_lt] at n; have := mul_nonneg n s0.le; linarith
            linarith
          · rw [hlo, decide_eq_false g, ite_eq_right f]
            have := le_max_left ((p j * s j - (t - X)) * (c j / s j)) ((t - X - p j * s j) * (s j / c j))
            have : y i - d i / 2 + d i - Y ≤ (p j * s j - (t - X)) * (c j / s j) := by rw [q1, le_div_iff₀ s0]; linarith
            unfold low; linarith
        · right
          have r := mul_lt_mul_of_pos_right (show t - X < x i - d i / 2 + d i - X by linarith) s0
          by_cases g : p j * c j < t - X
          · have := mul_lt_mul_of_pos_right g s0
            have : Y + p j * (c j + s j) - (y i - d i / 2) < 0 := by
              by_contra n; rw [not_lt] at n; have := mul_nonneg n c0.le; linarith
            linarith
          · rw [hhi, decide_eq_false g, ite_eq_right f]
            have := min_le_left (p j * c j + (t - X) * (s j / c j)) (p j * s j + (p j * (c j + s j) - (t - X)) * (c j / s j))
            have : Y + p j * (c j + s j) - (y i - d i / 2) ≤ (p j * c j - (t - X)) * (s j / c j) := by rw [q2, le_div_iff₀ c0]; linarith
            unfold high; linarith
        · left
          have r := mul_le_mul_of_nonneg_right (show p j * (c j + s j) - (t - X) ≤ X + p j * (c j + s j) - (x i - d i / 2) by linarith) s0.le
          by_cases g : p j * s j < t - X
          · rw [hlo, decide_eq_true g, ite_eq_right f]
            have := le_max_right ((p j * s j - (t - X)) * (c j / s j)) ((t - X - p j * s j) * (s j / c j))
            have : y i - d i / 2 + d i - Y ≤ (t - X - p j * s j) * (s j / c j) := by rw [q2, le_div_iff₀ c0]; linarith
            unfold low; linarith
          · have := mul_le_mul_of_nonneg_right (not_lt.1 g) s0.le
            have : y i - d i / 2 + d i - Y ≤ 0 := by
              by_contra n; rw [not_le] at n; have := mul_pos n c0; linarith
            linarith
        · right
          have r := mul_le_mul_of_nonneg_right (show p j * (c j + s j) - (t - X) ≤ X + p j * (c j + s j) - (x i - d i / 2) by linarith) c0.le
          by_cases g : p j * c j < t - X
          · rw [hhi, decide_eq_true g, ite_eq_right f]
            have := min_le_right (p j * c j + (t - X) * (s j / c j)) (p j * s j + (p j * (c j + s j) - (t - X)) * (c j / s j))
            have : Y + p j * (c j + s j) - (y i - d i / 2) ≤ (t - X - p j * c j) * (c j / s j) := by rw [q1, le_div_iff₀ s0]; linarith
            unfold high; linarith
          · have := mul_le_mul_of_nonneg_right (not_lt.1 g) c0.le
            have : Y + p j * (c j + s j) - (y i - d i / 2) ≤ 0 := by
              by_contra n; rw [not_le] at n; have := mul_pos n s0; linarith
            linarith
    have hh : hi - lo ≥ high (p j) (c j) (s j) (t - X) - low (p j) (c j) (s j) (t - X) + ((if free (decide (p j * s j < t - X), false) then low (p j) (c j) (s j) (t - X) else 0) + (if free (decide (p j * c j < t - X), true) then p j * (c j + s j) - high (p j) (c j) (s j) (t - X) else 0)) := by
      rw [hlo, hhi]; split_ifs <;> linarith
    beta_reduce
    linarith
end F10
