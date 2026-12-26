/- A verified checker for linear certificates whose coefficients are integer polynomials in one real number q. -/
import F10.Crossing
namespace F10.Tilt

abbrev Poly := List ℤ

def addP : Poly → Poly → Poly
  | [], r => r
  | p, [] => p
  | a :: p, b :: r => (a + b) :: addP p r
def smulP (c : ℤ) (p : Poly) : Poly := p.map (fun a => c * a)
def mulP : Poly → Poly → Poly
  | [], _ => []
  | a :: p, r => addP (smulP a r) (0 :: mulP p r)
def zeroP (p : Poly) : Bool := p.all (fun a => a == 0)
def eqP (p r : Poly) : Bool := zeroP (addP p (smulP (-1) r))

def ev (q : ℝ) : Poly → ℝ
  | [] => 0
  | a :: p => a + q * ev q p

theorem ev_add (q : ℝ) : ∀ p r, ev q (addP p r) = ev q p + ev q r
  | [], r => by simp [addP, ev]
  | a :: p, [] => by simp [addP, ev]
  | a :: p, b :: r => by simp only [addP, ev, ev_add q p r]; push_cast; ring
theorem ev_smul (q : ℝ) (c : ℤ) (p : Poly) : ev q (smulP c p) = c * ev q p := by
  unfold smulP; induction p with
  | nil => simp [ev]
  | cons a p ih => simp only [List.map_cons, ev, ih]; push_cast; ring
theorem ev_mul (q : ℝ) : ∀ p r, ev q (mulP p r) = ev q p * ev q r
  | [], r => by simp [mulP, ev]
  | a :: p, r => by simp only [mulP, ev_add, ev_smul, ev, ev_mul q p r]; push_cast; ring
theorem ev_zero (q : ℝ) (p : Poly) (h : zeroP p = true) : ev q p = 0 := by
  unfold zeroP at h; induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp only [ev, h.1, ih h.2]; simp
theorem ev_eq (q : ℝ) (p r : Poly) (h : eqP p r = true) : ev q p = ev q r := by
  have := ev_zero q _ h; rw [ev_add, ev_smul] at this; push_cast at this; linarith

/-! Signs: on [A/K, B/K] write p(q) (K (S + T))^n as a form in S = K q - A and T = B - K q. -/

/-- homogeneous form Σ cᵢ Sⁱ Tⁿ⁻ⁱ -/
def hev (S T : ℝ) : List ℤ → ℝ
  | [] => 0
  | c :: l => c * T ^ l.length + S * hev S T l

/-- multiply by α T + β S -/
def linP (α β : ℤ) (l : List ℤ) : List ℤ := addP (smulP α l ++ [0]) (0 :: smulP β l)

def trans (A B K : ℤ) : Poly → List ℤ × List ℤ
  | [] => ([], [1])
  | c :: p => let h := trans A B K p; (addP (smulP c h.2) (linP A B h.1), linP K K h.2)

theorem len_smul (c : ℤ) (l : List ℤ) : (smulP c l).length = l.length := by simp [smulP]
theorem len_add : ∀ l m : List ℤ, l.length = m.length → (addP l m).length = l.length
  | [], [], _ => rfl
  | a :: l, b :: m, h => by simp only [addP, List.length_cons]; rw [len_add l m (by simpa using h)]
theorem len_lin (α β : ℤ) (l : List ℤ) : (linP α β l).length = l.length + 1 := by
  unfold linP; rw [len_add _ _ (by simp [len_smul])]; simp [len_smul]

theorem hev_add (S T : ℝ) : ∀ l m : List ℤ, l.length = m.length → hev S T (addP l m) = hev S T l + hev S T m
  | [], [], _ => by simp [addP, hev]
  | a :: l, b :: m, h => by
    have h' : l.length = m.length := by simpa using h
    simp only [addP, hev, len_add l m h', hev_add S T l m h', h']; push_cast; ring
theorem hev_smul (S T : ℝ) (c : ℤ) (l : List ℤ) : hev S T (smulP c l) = c * hev S T l := by
  induction l with
  | nil => simp [smulP, hev]
  | cons a l ih =>
    have : smulP c (a :: l) = c * a :: smulP c l := rfl
    rw [this, hev, hev, ih, len_smul]; push_cast; ring
theorem hev_snoc (S T : ℝ) : ∀ l : List ℤ, hev S T (l ++ [0]) = T * hev S T l
  | [] => by simp [hev]
  | a :: l => by simp only [List.cons_append, hev, hev_snoc S T l, List.length_append, List.length_singleton]; ring
theorem hev_lin (S T : ℝ) (α β : ℤ) (l : List ℤ) : hev S T (linP α β l) = (α * T + β * S) * hev S T l := by
  unfold linP
  rw [hev_add _ _ _ _ (by simp [len_smul]), hev_snoc, hev_smul, hev, hev_smul]; push_cast; ring

theorem trans_len (A B K : ℤ) : ∀ p, (trans A B K p).1.length = p.length ∧ (trans A B K p).2.length = p.length + 1
  | [] => by simp [trans]
  | c :: p => by
    obtain ⟨h1, h2⟩ := trans_len A B K p
    simp only [trans, len_lin, h2, List.length_cons, and_true]
    rw [len_add _ _ (by rw [len_smul, len_lin, h1, h2]), len_smul, h2]

theorem trans_ev (A B K : ℤ) (S T q : ℝ) (hq : (A : ℝ) * T + B * S = q * (K * (S + T))) : ∀ p,
    hev S T (trans A B K p).2 = (K * (S + T)) ^ p.length ∧ hev S T (trans A B K p).1 * (K * (S + T)) = ev q p * (K * (S + T)) ^ p.length
  | [] => by simp [trans, hev, ev]
  | c :: p => by
    obtain ⟨h1, h2⟩ := trans_ev A B K S T q hq p
    obtain ⟨l1, l2⟩ := trans_len A B K p
    constructor
    · simp only [trans, hev_lin, h1, List.length_cons]; ring
    · simp only [trans]
      rw [hev_add _ _ _ _ (by rw [len_smul, len_lin, l1, l2]), hev_smul, hev_lin, h1, hq, ev, List.length_cons]
      linear_combination (q * (K * (S + T))) * h2

def nonnegL (l : List ℤ) : Bool := l.all (fun a => decide (0 ≤ a))

theorem hev_nonneg {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) : ∀ l : List ℤ, nonnegL l = true → 0 ≤ hev S T l
  | [], _ => le_rfl
  | a :: l, h => by
    simp only [nonnegL, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have := hev_nonneg hS hT l h.2
    have a0 : (0:ℝ) ≤ a := by exact_mod_cast h.1
    simp only [hev]; positivity

/-- the last coefficient is positive, and the first one is, unless A = 0 -/
def posL (A : ℤ) (l : List ℤ) : Bool := nonnegL l && decide (0 < l.getLastD 0) && (A == 0 || decide (0 < l.headD 0))

theorem hev_last {S T : ℝ} (hS : 0 < S) (hT : 0 ≤ T) : ∀ l : List ℤ, nonnegL l = true → 0 < l.getLastD 0 → 0 < hev S T l
  | [], _, h => absurd h (by simp)
  | [a], _, h => by have : (0:ℝ) < a := by exact_mod_cast (by simpa using h : 0 < a)
                    simpa [hev] using this
  | a :: b :: l, h, h' => by
    simp only [nonnegL, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have := hev_last hS hT (b :: l) (by simp only [nonnegL, List.all_cons, Bool.and_eq_true, decide_eq_true_eq]; exact h.2) (by simpa using h')
    have a0 : (0:ℝ) ≤ a := by exact_mod_cast h.1
    rw [hev]; have := mul_pos hS this; have := mul_nonneg a0 (pow_nonneg hT (b :: l).length); linarith

section
variable {A B K : ℤ} {q : ℝ}

theorem nonneg_ok (hK : 0 < K) (hAB : A < B) (h1 : (A : ℝ) ≤ K * q) (h2 : K * q ≤ B) (p : Poly) (h : nonnegL (trans A B K p).1 = true) : 0 ≤ ev q p := by
  have k0 : (0:ℝ) < K := by exact_mod_cast hK
  have ab : (A:ℝ) < B := by exact_mod_cast hAB
  have e := (trans_ev A B K (K * q - A) (B - K * q) q (by ring) p).2
  have n := hev_nonneg (S := K * q - A) (T := B - K * q) (by linarith) (by linarith) _ h
  have w : (0:ℝ) < K * ((K * q - A) + (B - K * q)) := mul_pos k0 (by linarith)
  have := mul_nonneg n w.le
  rw [e] at this
  exact nonneg_of_mul_nonneg_left this (pow_pos w _)

theorem pos_ok (hK : 0 < K) (hAB : A < B) (q0 : 0 < q) (h1 : (A : ℝ) ≤ K * q) (h2 : K * q ≤ B) (p : Poly) (h : posL A (trans A B K p).1 = true) : 0 < ev q p := by
  have k0 : (0:ℝ) < K := by exact_mod_cast hK
  have ab : (A:ℝ) < B := by exact_mod_cast hAB
  have e := (trans_ev A B K (K * q - A) (B - K * q) q (by ring) p).2
  have w : (0:ℝ) < K * ((K * q - A) + (B - K * q)) := mul_pos k0 (by linarith)
  simp only [posL, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨a1, a2⟩, a3⟩ := h
  have n : 0 < hev (K * q - A) (B - K * q) (trans A B K p).1 := by
    rcases h1.eq_or_lt with z | z
    · have A0 : A ≠ 0 := by rintro rfl; have := mul_pos k0 q0; push_cast at z; linarith
      have a3 := a3.resolve_left A0
      generalize (trans A B K p).1 = l at *
      cases l with
      | nil => simp at a3
      | cons c l =>
        have c0 : (0:ℝ) < c := by exact_mod_cast (by simpa using a3 : 0 < c)
        rw [show (K:ℝ) * q - A = 0 by linarith, hev, zero_mul, add_zero]
        exact mul_pos c0 (pow_pos (by linarith) _)
    · exact hev_last (by linarith) (by linarith) _ a1 a2
  have := mul_pos n w
  rw [e] at this
  exact pos_of_mul_pos_left this (pow_pos w _).le
end

/-! Rows and certificates -/

/-- Σ coefficient(q) · v(index) ≤ right side(q) -/
structure Row where
  form : List (Poly × ℕ)
  rhs : Poly

def evF (q : ℝ) (v : ℕ → ℝ) : List (Poly × ℕ) → ℝ
  | [] => 0
  | p :: l => ev q p.1 * v p.2 + evF q v l

def Holds (q : ℝ) (v : ℕ → ℝ) (r : Row) : Prop := evF q v r.form ≤ ev q r.rhs

/-- certificates on an interval of q -/
inductive P
  | cut (m k : ℕ) (l r : P)                  -- q ≤ m/k or q ≥ m/k
  | sgn (g : Poly) (l r : P)                 -- g(q) ≥ 0 or -g(q) ≥ 0
  /-- D; polynomials (true: to be multiplied by the current g); multipliers: row, polynomial; the slack -/
  | cert (D : Poly) (ps : List (Bool × Poly)) (ms : List (ℕ × ℕ)) (V : Bool × Poly)

inductive T
  | leaf (p : P)
  | node2 (i : ℕ) (a b : T)
  | node3 (i : ℕ) (a b c : T)

def full (g : Poly) (p : Bool × Poly) : Poly := if p.1 then mulP g p.2 else p.2

def sumR (rows : List Row) (ps : List Poly) : List (ℕ × ℕ) → Option (List (Poly × ℕ) × Poly)
  | [] => some ([], [])
  | (i, j) :: l => match rows[i]?, ps[j]?, sumR rows ps l with
    | some r, some p, some (f, h) => some (r.form.map (fun z => (mulP p z.1, z.2)) ++ f, addP (mulP p r.rhs) h)
    | _, _, _ => none

def coef (i : ℕ) : List (Poly × ℕ) → Poly
  | [] => []
  | p :: l => if p.2 == i then addP p.1 (coef i l) else coef i l

/-- a = an/ad, b = bn/bd -/
def checkP (rows : List Row) (g : Poly) : P → ℕ → ℕ → ℕ → ℕ → Bool
  | .cut m k l r, an, ad, bn, bd => Nat.blt 0 k && checkP rows g l an ad m k && checkP rows g r m k bn bd
  | .sgn g' l r, an, ad, bn, bd => checkP rows g' l an ad bn bd && checkP rows (smulP (-1) g') r an ad bn bd
  | .cert D ps ms V, an, ad, bn, bd =>
    let A : ℤ := an * bd; let B : ℤ := bn * ad; let K : ℤ := ad * bd
    Nat.blt 0 ad && Nat.blt 0 bd && decide (A < B) && posL A (trans A B K D).1 && ps.all (fun p => nonnegL (trans A B K p.2).1) && nonnegL (trans A B K V.2).1 &&
      match sumR rows (ps.map (full g)) ms with
      | some (f, h) => f.all (fun z => Nat.blt z.2 29) && (List.range 29).all (fun i => eqP (coef i f) (if i < 9 then D else [])) &&
          zeroP (addP (addP D h) (full g V))
      | none => false

theorem evF_append (q : ℝ) (v : ℕ → ℝ) (f g : List (Poly × ℕ)) : evF q v (f ++ g) = evF q v f + evF q v g := by
  induction f with
  | nil => simp [evF]
  | cons p l ih => simp only [List.cons_append, evF, ih]; ring
theorem evF_mul (q : ℝ) (v : ℕ → ℝ) (p : Poly) (f : List (Poly × ℕ)) : evF q v (f.map (fun z => (mulP p z.1, z.2))) = ev q p * evF q v f := by
  induction f with
  | nil => simp [evF]
  | cons a l ih => simp only [List.map_cons, evF, ih, ev_mul]; ring

open Finset in
theorem evF_coef (q : ℝ) (v : ℕ → ℝ) (f : List (Poly × ℕ)) (h : ∀ p ∈ f, p.2 < 29) : evF q v f = ∑ i ∈ range 29, ev q (coef i f) * v i := by
  induction f with
  | nil => simp [evF, coef, ev]
  | cons p l ih =>
    have h1 := h p (List.mem_cons_self ..)
    have ih' := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have e : ∀ i ∈ range 29, ev q (coef i (p :: l)) * v i = (if i = p.2 then ev q p.1 * v p.2 else 0) + ev q (coef i l) * v i := by
      intro i _
      rw [show coef i (p :: l) = if p.2 == i then addP p.1 (coef i l) else coef i l from rfl]
      by_cases c : i = p.2
      · subst c; simp [ev_add]; ring
      · have : (p.2 == i) = false := by simp; exact fun a => c a.symm
        simp [this, c]
    rw [sum_congr rfl e, sum_add_distrib, ← ih', sum_ite_eq' (range 29) p.2]
    simp [h1, evF]

section
variable {q : ℝ} {v : ℕ → ℝ}

theorem sumR_ok {rows : List Row} (H : ∀ r ∈ rows, Holds q v r) {ps : List Poly} (hp : ∀ p ∈ ps, 0 ≤ ev q p) : ∀ (ms : List (ℕ × ℕ)) f h,
    sumR rows ps ms = some (f, h) → evF q v f ≤ ev q h
  | [], f, h, e => by simp only [sumR, Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e; simp [evF, ev]
  | (i, j) :: l, f, h, e => by
    simp only [sumR] at e
    split at e
    · rename_i r p f' h' e1 e2 e3
      simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
      rw [evF_append, evF_mul, ev_add, ev_mul]
      have a := mul_le_mul_of_nonneg_left (H r (List.mem_of_getElem? e1)) (hp p (List.mem_of_getElem? e2))
      have b := sumR_ok H hp l f' h' e3
      linarith
    · exact absurd e (by simp)

theorem full_ok {g : Poly} (hg : 0 ≤ ev q g) (p : Bool × Poly) (h : 0 ≤ ev q p.2) : 0 ≤ ev q (full g p) := by
  unfold full; split_ifs
  · rw [ev_mul]; exact mul_nonneg hg h
  · exact h

open Finset in
theorem checkP_ok {rows : List Row} (H : ∀ r ∈ rows, Holds q v r) (q0 : 0 < q) : ∀ (p : P) (g : Poly) (an ad bn bd : ℕ), 0 ≤ ev q g → 0 < ad → 0 < bd →
    (an : ℝ) ≤ ad * q → bd * q ≤ bn → checkP rows g p an ad bn bd = true → ∑ i ∈ range 9, v i ≤ -1
  | .cut m k l r, g, an, ad, bn, bd, hg, ha, hb, h1, h2, c => by
    simp only [checkP, Bool.and_eq_true, Nat.blt_eq] at c
    obtain ⟨⟨c1, c2⟩, c3⟩ := c
    rcases le_total ((k:ℝ) * q) m with h | h
    · exact checkP_ok H q0 l g an ad m k hg ha c1 h1 h c2
    · exact checkP_ok H q0 r g m k bn bd hg c1 hb h h2 c3
  | .sgn g' l r, g, an, ad, bn, bd, hg, ha, hb, h1, h2, c => by
    simp only [checkP, Bool.and_eq_true] at c
    rcases le_total 0 (ev q g') with h | h
    · exact checkP_ok H q0 l g' an ad bn bd h ha hb h1 h2 c.1
    · exact checkP_ok H q0 r _ an ad bn bd (by rw [ev_smul]; push_cast; linarith) ha hb h1 h2 c.2
  | .cert D ps ms V, g, an, ad, bn, bd, hg, ha, hb, h1, h2, c => by
    simp only [checkP, Bool.and_eq_true, decide_eq_true_eq] at c
    obtain ⟨⟨⟨⟨⟨⟨_, _⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩ := c
    have ha' : (0:ℝ) < ad := by exact_mod_cast ha
    have hb' : (0:ℝ) < bd := by exact_mod_cast hb
    have K0 : (0:ℤ) < (ad:ℤ) * bd := by positivity
    have i1 : (((an:ℤ) * bd : ℤ) : ℝ) ≤ (((ad:ℤ) * bd : ℤ) : ℝ) * q := by push_cast; have := mul_le_mul_of_nonneg_right h1 hb'.le; linarith
    have i2 : (((ad:ℤ) * bd : ℤ) : ℝ) * q ≤ (((bn:ℤ) * ad : ℤ) : ℝ) := by push_cast; have := mul_le_mul_of_nonneg_right h2 ha'.le; linarith
    have D0 := pos_ok K0 c3 q0 i1 i2 D c4
    have V0 := full_ok hg V (nonneg_ok K0 c3 i1 i2 V.2 c6)
    have P0 : ∀ p ∈ ps.map (full g), 0 ≤ ev q p := by
      intro p hp; obtain ⟨p', h', rfl⟩ := List.mem_map.1 hp
      exact full_ok hg p' (nonneg_ok K0 c3 i1 i2 p'.2 (List.all_eq_true.1 c5 p' h'))
    split at c7
    · rename_i f h e
      simp only [Bool.and_eq_true, List.all_eq_true] at c7
      obtain ⟨⟨d1, d2⟩, d3⟩ := c7
      have S := sumR_ok H P0 ms f h e
      rw [evF_coef q v f (fun p hp => by simpa [Nat.blt_eq] using d1 p hp)] at S
      have Z := ev_zero q _ d3
      rw [ev_add, ev_add] at Z
      have : ∑ i ∈ range 29, ev q (coef i f) * v i = ev q D * ∑ i ∈ range 9, v i := by
        have e2 : ∀ i ∈ range 29, ev q (coef i f) * v i = if i < 9 then ev q D * v i else 0 := by
          intro i hi
          have := ev_eq q _ _ (d2 i (List.mem_range.2 (mem_range.1 hi)))
          rw [this]; split_ifs <;> simp [ev]
        rw [sum_congr rfl e2, ← sum_filter, mul_sum]
        refine sum_congr ?_ fun _ _ => rfl
        ext i; simp; omega
      rw [this] at S
      refine le_of_mul_le_mul_left ?_ D0; linarith
    · exact absurd c7 (by simp)

/-- the case tree; alts: the alternatives, of which one row holds each -/
def checkT (alts : List (List Row)) (N : ℕ × ℕ) : T → List Row → Bool
  | .leaf p, rows => checkP rows [] p 0 1 N.1 N.2
  | .node2 i a b, rows => match alts[i]? with
    | some [r0, r1] => checkT alts N a (rows ++ [r0]) && checkT alts N b (rows ++ [r1])
    | _ => false
  | .node3 i a b c, rows => match alts[i]? with
    | some [r0, r1, r2] => checkT alts N a (rows ++ [r0]) && checkT alts N b (rows ++ [r1]) && checkT alts N c (rows ++ [r2])
    | _ => false

open Finset in
theorem checkT_ok {alts : List (List Row)} (HA : ∀ a ∈ alts, ∃ r ∈ a, Holds q v r) (q0 : 0 < q) {N : ℕ × ℕ} (hN : 0 < N.2) (hq : N.2 * q ≤ N.1) : ∀ (t : T) (rows : List Row),
    (∀ r ∈ rows, Holds q v r) → checkT alts N t rows = true → ∑ i ∈ range 9, v i ≤ -1
  | .leaf p, rows, H, c => checkP_ok H q0 p [] 0 1 N.1 N.2 le_rfl one_pos hN (by simp; exact q0.le) hq c
  | .node2 i a b, rows, H, c => by
    simp only [checkT] at c
    split at c
    · rename_i r0 r1 e
      simp only [Bool.and_eq_true] at c
      obtain ⟨r, hr, h⟩ := HA _ (List.mem_of_getElem? e)
      have ext : ∀ s, Holds q v s → ∀ r ∈ rows ++ [s], Holds q v r := fun s hs r hr => by
        rcases List.mem_append.1 hr with h | h
        · exact H r h
        · rw [List.mem_singleton] at h; rw [h]; exact hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact checkT_ok HA q0 hN hq a _ (ext _ h) c.1
      · exact checkT_ok HA q0 hN hq b _ (ext _ h) c.2
    · exact absurd c (by simp)
  | .node3 i a b d, rows, H, c => by
    simp only [checkT] at c
    split at c
    · rename_i r0 r1 r2 e
      simp only [Bool.and_eq_true] at c
      obtain ⟨r, hr, h⟩ := HA _ (List.mem_of_getElem? e)
      have ext : ∀ s, Holds q v s → ∀ r ∈ rows ++ [s], Holds q v r := fun s hs r hr => by
        rcases List.mem_append.1 hr with h | h
        · exact H r h
        · rw [List.mem_singleton] at h; rw [h]; exact hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact checkT_ok HA q0 hN hq a _ (ext _ h) c.1.1
      · exact checkT_ok HA q0 hN hq b _ (ext _ h) c.1.2
      · exact checkT_ok HA q0 hN hq d _ (ext _ h) c.2
    · exact absurd c (by simp)
end
end F10.Tilt
