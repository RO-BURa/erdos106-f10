/- Lemma 22, the finite check: a verified checker for linear certificates. Nine intervals [x i, x i + d i), i < 9, in [0, 3]; 0, 1, 2, 3 are disjoint from left to right,
4, …, 8 are ordered by their left ends. r = (r₀, r₁, r₂, r₃): rᵢ of the intervals 4, …, 8 start before interval i. -/
import F10.Straighten
namespace F10.Chain
open Finset

/-- rows of a linear certificate -/
inductive Row
  | hi (i : ℕ) | lo (i : ℕ) | ch (i : ℕ) | srt (i : ℕ) | all8 (i : ℕ) | five
  | ord (a b : ℕ) | en (k : ℕ) | ld (f : ℕ) (ws : List (ℕ × ℕ))

/-- case tree: a node asks whether a ends before e starts -/
inductive T
  | leaf (D : ℕ) (rows : List (ℕ × Row))
  | node (a e : ℕ) (t0 t1 : T)

/-- does a start before b (or at the same point), by r? -/
def leb (r : List ℕ) (a b : ℕ) : Bool :=
  if a < 4 then (if b < 4 then a ≤ b else r.getD a 9 ≤ b - 4)
  else (if b < 4 then a - 4 < r.getD b 0 else a ≤ b)

abbrev Form := List (ℤ × ℕ)

def nd : List ℕ → Bool
  | [] => true
  | a :: l => l.all (fun b => !(a == b)) && nd l

/-- linear form and right side of a row, if the row is justified; index i < 9 means d i, index i + 9 means x i -/
def form (r : List ℕ) (en con : List (ℕ × ℕ)) : Row → Option (Form × ℤ)
  | .hi i => if i < 9 then some ([(1, i), (1, i + 9)], 3) else none
  | .lo i => if i < 9 then some ([(-1, i + 9)], 0) else none
  | .ch i => if i < 3 then some ([(1, i), (1, i + 9), (-1, i + 10)], 0) else none
  | .srt i => if 4 ≤ i ∧ i < 8 then some ([(1, i + 9), (-1, i + 10)], 0) else none
  | .all8 i => if i < 9 then some ((-1, i) :: (List.range 9).map (fun j => (1, j)), 8) else none
  | .five => some ([(1, 4), (1, 5), (1, 6), (1, 7), (1, 8)], 6)
  | .ord a b => if a < 9 ∧ b < 9 ∧ leb r a b = true then some ([(1, a + 9), (-1, b + 9)], 0) else none
  | .en k => match en[k]? with
    | some (a, e) => some ([(1, a), (1, a + 9), (-1, e + 9)], 0)
    | none => none
  | .ld f ws =>
    if f < 9 ∧ nd (f :: ws.map Prod.fst) = true ∧ ws.all (fun w => match con[w.2]? with
        | some (a, e) => a == w.1 && leb r a f && leb r f e
        | none => false) = true
    then some ((f :: ws.map Prod.fst).map (fun j => (1, j)), 3) else none

/-- the weighted sum of the rows -/
def total (r : List ℕ) (en con : List (ℕ × ℕ)) : List (ℕ × Row) → Option (Form × ℤ)
  | [] => some ([], 0)
  | (m, w) :: l => match form r en con w, total r en con l with
    | some (f, h), some (g, h') => some (f.map (fun p => ((m : ℤ) * p.1, p.2)) ++ g, m * h + h')
    | _, _ => none

def coef (i : ℕ) : Form → ℤ
  | [] => 0
  | p :: l => if p.2 == i then p.1 + coef i l else coef i l

def check (r : List ℕ) : T → List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | .leaf D rows, en, con => match total r en con rows with
    | some (f, h) => Nat.blt 0 D && f.all (fun p => Nat.blt p.2 18) && (List.range 18).all (fun i => coef i f == if i < 9 then (D : ℤ) else 0) && decide (2 * h ≤ 17 * (D : ℤ))
    | none => false
  | .node a e t0 t1, en, con => Nat.blt a 9 && Nat.blt e 9 && leb r a e && check r t0 (en ++ [(a, e)]) con && check r t1 en (con ++ [(a, e)])

/-- the facts about the intervals -/
structure Sys (x d : ℕ → ℝ) (r : List ℕ) : Prop where
  hi : ∀ i < 9, d i + x i ≤ 3
  lo : ∀ i < 9, 0 ≤ x i
  ch : ∀ i < 3, d i + x i ≤ x (i + 1)
  srt : ∀ i, 4 ≤ i → i < 8 → x i ≤ x (i + 1)
  all8 : ∀ i < 9, ∑ j ∈ range 9, d j - d i ≤ 8
  five : d 4 + d 5 + d 6 + d 7 + d 8 ≤ 6
  ord : ∀ a < 9, ∀ b < 9, leb r a b = true → x a ≤ x b
  pos : ∀ i < 9, 0 < d i
  load : ∀ t, ∀ S : Finset ℕ, S ⊆ range 9 → (∀ i ∈ S, x i ≤ t ∧ t < x i + d i) → ∑ i ∈ S, d i ≤ 3

def val (x d : ℕ → ℝ) (i : ℕ) : ℝ := if i < 9 then d i else x (i - 9)

def ev (v : ℕ → ℝ) : Form → ℝ
  | [] => 0
  | p :: l => p.1 * v p.2 + ev v l

theorem ev_append (v : ℕ → ℝ) (f g : Form) : ev v (f ++ g) = ev v f + ev v g := by
  induction f with
  | nil => simp [ev]
  | cons p l ih => simp only [List.cons_append, ev, ih]; ring

theorem ev_smul (v : ℕ → ℝ) (m : ℕ) (f : Form) : ev v (f.map (fun p => ((m : ℤ) * p.1, p.2))) = m * ev v f := by
  induction f with
  | nil => simp [ev]
  | cons p l ih => simp only [List.map_cons, ev, ih]; push_cast; ring

theorem ev_coef (v : ℕ → ℝ) (f : Form) (h : ∀ p ∈ f, p.2 < 18) : ev v f = ∑ i ∈ range 18, (coef i f : ℝ) * v i := by
  induction f with
  | nil => simp [ev, coef]
  | cons p l ih =>
    have h1 := h p (List.mem_cons_self ..)
    have ih' := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have e : ∀ i ∈ range 18, (coef i (p :: l) : ℝ) * v i = (if i = p.2 then (p.1 : ℝ) * v p.2 else 0) + (coef i l : ℝ) * v i := by
      intro i _
      rw [show coef i (p :: l) = if p.2 == i then p.1 + coef i l else coef i l from rfl]
      by_cases c : i = p.2
      · subst c; simp; ring
      · have : (p.2 == i) = false := by simp; exact fun q => c q.symm
        simp [this, c]
    rw [sum_congr rfl e, sum_add_distrib, ← ih', sum_ite_eq' (range 18) p.2]
    simp [h1, ev]

theorem ev_ones (v : ℕ → ℝ) (l : List ℕ) : ev v (l.map (fun j => ((1 : ℤ), j))) = (l.map v).sum := by
  induction l with
  | nil => simp [ev]
  | cons a l ih => simp [ev, ih]

theorem nd_nodup : ∀ l : List ℕ, nd l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    simp only [nd, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
    exact List.nodup_cons.2 ⟨fun m => h.1 a m rfl, nd_nodup l h.2⟩

section
variable {x d : ℕ → ℝ} {r : List ℕ} {en con : List (ℕ × ℕ)}

/-- answers given so far -/
def Ok (x d : ℕ → ℝ) (en con : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ en, p.1 < 9 ∧ p.2 < 9 ∧ d p.1 + x p.1 ≤ x p.2) ∧ (∀ p ∈ con, p.1 < 9 ∧ p.2 < 9 ∧ x p.2 < x p.1 + d p.1)

theorem form_ok (H : Sys x d r) (O : Ok x d en con) (w : Row) (f : Form) (h : ℤ) (e : form r en con w = some (f, h)) : ev (val x d) f ≤ h := by
  have vd : ∀ i, i < 9 → val x d i = d i := fun i hi => by simp [val, hi]
  have vx : ∀ i, val x d (i + 9) = x i := fun i => by simp [val]
  cases w with
  | hi i =>
    simp only [form] at e; split_ifs at e with c
    simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
    simp only [ev, vd i c, vx]; push_cast; linarith [H.hi i c]
  | lo i =>
    simp only [form] at e; split_ifs at e with c
    simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
    simp only [ev, vx]; push_cast; linarith [H.lo i c]
  | ch i =>
    simp only [form] at e; split_ifs at e with c
    simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
    have := vx (i + 1); rw [show i + 1 + 9 = i + 10 by ring] at this
    simp only [ev, vd i (by omega), vx, this]; push_cast; linarith [H.ch i c]
  | srt i =>
    simp only [form] at e; split_ifs at e with c
    simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
    have := vx (i + 1); rw [show i + 1 + 9 = i + 10 by ring] at this
    simp only [ev, vx, this]; push_cast; linarith [H.srt i c.1 c.2]
  | all8 i =>
    simp only [form] at e; split_ifs at e with c
    simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
    rw [ev, ev_ones, vd i c]
    have : ((List.range 9).map (val x d)).sum = ∑ j ∈ range 9, d j := by simp [sum_range_succ, val, List.range_succ]; ring
    rw [this]; push_cast; linarith [H.all8 i c]
  | five =>
    simp only [form, Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
    simp only [ev, vd 4 (by norm_num), vd 5 (by norm_num), vd 6 (by norm_num), vd 7 (by norm_num), vd 8 (by norm_num)]; push_cast; linarith [H.five]
  | ord a b =>
    simp only [form] at e; split_ifs at e with c
    simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
    simp only [ev, vx]; push_cast; linarith [H.ord a c.1 b c.2.1 c.2.2]
  | en k =>
    simp only [form] at e
    split at e
    · rename_i a b hk
      simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
      obtain ⟨h1, h2, h3⟩ := O.1 _ (List.mem_of_getElem? hk)
      simp only [ev, vx, vd a h1]; push_cast; simp only at h3; linarith
    · exact absurd e (by simp)
  | ld g ws =>
    simp only [form] at e; split_ifs at e with c
    simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
    obtain ⟨c1, c2, c3⟩ := c
    have N := nd_nodup _ c2
    rw [ev_ones]
    have mem : ∀ i ∈ (g :: ws.map Prod.fst), i < 9 ∧ x i ≤ x g ∧ x g < x i + d i := by
      intro i hi
      rcases List.mem_cons.1 hi with rfl | hi
      · exact ⟨c1, le_rfl, by linarith [H.pos i c1]⟩
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hi
        have := List.all_eq_true.1 c3 w hw
        split at this
        · rename_i a b hk
          simp only [Bool.and_eq_true, beq_iff_eq] at this
          obtain ⟨⟨rfl, t2⟩, t3⟩ := this
          obtain ⟨h1, h2, h3⟩ := O.2 _ (List.mem_of_getElem? hk)
          simp only at h1 h2 h3
          exact ⟨h1, H.ord _ h1 g c1 t2, lt_of_le_of_lt (H.ord g c1 b h2 t3) h3⟩
        · exact absurd this (by simp)
    have L := H.load (x g) (g :: ws.map Prod.fst).toFinset (fun i hi => mem_range.2 (mem i (List.mem_toFinset.1 hi)).1) (fun i hi => (mem i (List.mem_toFinset.1 hi)).2)
    rw [List.sum_toFinset _ N] at L
    have : (g :: ws.map Prod.fst).map (val x d) = (g :: ws.map Prod.fst).map d := List.map_congr_left fun i hi => vd i (mem i hi).1
    rw [this]; push_cast; exact L

theorem total_ok (H : Sys x d r) (O : Ok x d en con) : ∀ (l : List (ℕ × Row)) (f : Form) (h : ℤ), total r en con l = some (f, h) → ev (val x d) f ≤ h
  | [], f, h, e => by simp only [total, Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e; simp [ev]
  | (m, w) :: l, f, h, e => by
    simp only [total] at e
    split at e
    · rename_i f1 h1 g1 h2 e1 e2
      simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
      rw [ev_append, ev_smul]
      have a := mul_le_mul_of_nonneg_left (form_ok H O w f1 h1 e1) (Nat.cast_nonneg (α := ℝ) m)
      have b := total_ok H O l g1 h2 e2
      push_cast; linarith
    · exact absurd e (by simp)

/-- soundness of the checker -/
theorem check_ok (H : Sys x d r) : ∀ (t : T) (en con : List (ℕ × ℕ)), Ok x d en con → check r t en con = true → ∑ j ∈ range 9, d j ≤ 17 / 2
  | .leaf D rows, en, con, O, c => by
    simp only [check] at c
    split at c
    · rename_i f h e
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at c
      obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := c
      have D0 : 0 < D := by simpa [Nat.blt_eq] using c1
      have T := total_ok H O rows f h e
      rw [ev_coef _ f (fun p hp => by simpa [Nat.blt_eq] using c2 p hp)] at T
      have : ∑ i ∈ range 18, (coef i f : ℝ) * val x d i = D * ∑ j ∈ range 9, d j := by
        rw [sum_congr rfl fun i hi => by rw [c3 i (List.mem_range.2 (mem_range.1 hi))]]
        simp [sum_range_succ, val]; ring
      rw [this] at T
      have D1 : (0:ℝ) < D := by exact_mod_cast D0
      have c4' : 2 * (h:ℝ) ≤ 17 * D := by exact_mod_cast c4
      refine le_of_mul_le_mul_left ?_ D1; linarith
    · exact absurd c (by simp)
  | .node a e t0 t1, en, con, O, c => by
    simp only [check, Bool.and_eq_true] at c
    obtain ⟨⟨⟨⟨c1, c2⟩, _⟩, c4⟩, c5⟩ := c
    have a9 : a < 9 := by simpa [Nat.blt_eq] using c1
    have e9 : e < 9 := by simpa [Nat.blt_eq] using c2
    rcases le_or_gt (d a + x a) (x e) with q | q
    · refine check_ok H t0 _ _ ⟨fun p hp => ?_, O.2⟩ c4
      rcases List.mem_append.1 hp with hp | hp
      · exact O.1 p hp
      · rw [List.mem_singleton] at hp; subst hp; exact ⟨a9, e9, q⟩
    · refine check_ok H t1 _ _ ⟨O.1, fun p hp => ?_⟩ c5
      rcases List.mem_append.1 hp with hp | hp
      · exact O.2 p hp
      · rw [List.mem_singleton] at hp; subst hp; exact ⟨a9, e9, by simp only; linarith⟩
end
end F10.Chain
