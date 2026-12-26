/- Lemma 23: the four squares around P. -/
import F10.Pattern
import F10.CrossingCheck
namespace F10
open Cross

/-- what a type (h, v, e) says about the square [X, X + D] × [Y, Y + D] and P with box corner (PX, PY) -/
structure Sem (hh vv ee : ℕ) (X Y D PX PY p c s : ℝ) : Prop where
  h0 : hh = 0 → X + D ≤ PX
  h0' : hh ≠ 0 → PX < X + D
  h2 : hh = 2 → PX + p * (c + s) ≤ X
  h2' : hh ≠ 2 → X < PX + p * (c + s)
  v0 : vv = 0 → Y + D ≤ PY
  v0' : vv ≠ 0 → PY < Y + D
  v2 : vv = 2 → PY + p * (c + s) ≤ Y
  v2' : vv ≠ 2 → Y < PY + p * (c + s)
  e0 : ee ≠ 0 → hh = 1 ∧ vv = 1
  e1 : ee = 1 → (X + D - PX) * c + (Y + D - PY) * s ≤ p * (s * c)
  e2 : ee = 2 → (PX + p * (c + s) - X) * s + (Y + D - PY) * c ≤ p * (s * c)
  e3 : ee = 3 → (X + D - PX) * s + (PY + p * (c + s) - Y) * c ≤ p * (s * c)
  e4 : ee = 4 → (PX + p * (c + s) - X) * c + (PY + p * (c + s) - Y) * s ≤ p * (s * c)

theorem Sem.swap {hh vv ee : ℕ} {X Y D PX PY p c s : ℝ} (H : Sem hh vv ee X Y D PX PY p c s) (h4 : ee ≤ 4) : Sem vv hh (fe ee) Y X D PY PX p s c := by
  have r := add_comm c s
  refine ⟨H.v0, H.v0', fun h => by rw [← r]; exact H.v2 h, fun h => by rw [← r]; exact H.v2' h, H.h0, H.h0', fun h => by rw [← r]; exact H.h2 h, fun h => by rw [← r]; exact H.h2' h,
    fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact (H.e0 (by rintro rfl; exact h rfl)).symm
  all_goals interval_cases ee <;> simp [fe] at h
  · linarith [H.e1 rfl]
  · linarith [H.e3 rfl]
  · linarith [H.e2 rfl]
  · linarith [H.e4 rfl]

theorem leg {r g a b p : ℝ} (hp : 0 < p) (a0 : 0 < a) (a1 : a ≤ 1) (b0 : 0 < b) (hg : 0 < g) (h : r * b + g * a ≤ p * (a * b)) : r < p := by
  have := mul_pos hg a0
  have h1 : r * b < p * a * b := by linarith
  have h2 := lt_of_mul_lt_mul_right h1 b0.le
  have := mul_le_mul_of_nonneg_left a1 hp.le; linarith

theorem rule_ok {adj : Bool} {ha va ea hb vb eb : ℕ} {Xa Ya Da Xb Yb Db PX PY p c s : ℝ} (hp : 0 < p) (c0 : 0 < c) (s0 : 0 < s) (h1 : c ^ 2 + s ^ 2 = 1)
    (A : Sem ha va ea Xa Ya Da PX PY p c s) (B : Sem hb vb eb Xb Yb Db PX PY p c s) (S : Xa + Da ≤ Xb) (o1 : Ya < Yb + Db) (o2 : Yb < Ya + Da)
    (gap : adj = true → Xb - (Xa + Da) < p) (hA : p < Da) (hB : p < Db) : rule adj ha va ea hb vb eb = true := by
  have c1 : c ≤ 1 := by nlinarith
  have s1 : s ≤ 1 := by nlinarith
  have u1 : 1 < c + s := by nlinarith [mul_pos c0 s0]
  have w1 : p < p * (c + s) := by have := mul_lt_mul_of_pos_left u1 hp; linarith
  have pc := mul_pos hp c0; have ps := mul_pos hp s0
  have e : p * (c * c + s * s) = p := by rw [show c * c + s * s = 1 by linarith, mul_one]
  have cc := mul_le_mul_of_nonneg_left c1 hp.le; have ss := mul_le_mul_of_nonneg_left s1 hp.le
  unfold rule
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false', beq_iff_eq, beq_eq_false_iff_ne, ne_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · by_contra q; push Not at q
    linarith [A.h2 q.1, B.h2' q.2]
  · by_contra q; push Not at q
    linarith [B.h0 q.1, A.h0' q.2]
  · by_contra q; push Not at q
    linarith [A.v0 q.1, B.v2 q.2]
  · by_contra q; push Not at q
    linarith [A.v2 q.1, B.v0 q.2]
  · by_contra q; push Not at q
    obtain ⟨⟨q1, q2⟩, q3⟩ := q
    have := gap (by simpa using q1); linarith [A.h0 q2, B.h2 q3]
  · by_contra q
    have q' : (ea = 3 ∨ ea = 4) ∧ vb = 0 := by tauto
    obtain ⟨q1, q2⟩ := q'
    have b0 := B.v0 q2
    have hv := A.e0 (by omega)
    have dx := A.h0' (by omega); have dx' := A.h2' (by omega)
    rcases q1 with q | q
    · have := leg (r := PY + p * (c + s) - Ya) (g := Xa + Da - PX) hp s0 s1 c0 (by linarith) (by linarith [A.e3 q]); linarith
    · have := leg (r := PY + p * (c + s) - Ya) (g := PX + p * (c + s) - Xa) hp c0 c1 s0 (by linarith) (by linarith [A.e4 q]); linarith
  · by_contra q
    have q' : (eb = 3 ∨ eb = 4) ∧ va = 0 := by tauto
    obtain ⟨q1, q2⟩ := q'
    have b0 := A.v0 q2
    have hv := B.e0 (by omega)
    have dx := B.h0' (by omega); have dx' := B.h2' (by omega)
    rcases q1 with q | q
    · have := leg (r := PY + p * (c + s) - Yb) (g := Xb + Db - PX) hp s0 s1 c0 (by linarith) (by linarith [B.e3 q]); linarith
    · have := leg (r := PY + p * (c + s) - Yb) (g := PX + p * (c + s) - Xb) hp c0 c1 s0 (by linarith) (by linarith [B.e4 q]); linarith
  · by_contra q
    have q' : (ea = 1 ∨ ea = 2) ∧ vb = 2 := by tauto
    obtain ⟨q1, q2⟩ := q'
    have b0 := B.v2 q2
    have hv := A.e0 (by omega)
    have dx := A.h0' (by omega); have dx' := A.h2' (by omega)
    rcases q1 with q | q
    · have := leg (r := Ya + Da - PY) (g := Xa + Da - PX) hp c0 c1 s0 (by linarith) (by linarith [A.e1 q]); linarith
    · have := leg (r := Ya + Da - PY) (g := PX + p * (c + s) - Xa) hp s0 s1 c0 (by linarith) (by linarith [A.e2 q]); linarith
  · by_contra q
    have q' : (eb = 1 ∨ eb = 2) ∧ va = 2 := by tauto
    obtain ⟨q1, q2⟩ := q'
    have b0 := A.v2 q2
    have hv := B.e0 (by omega)
    have dx := B.h0' (by omega); have dx' := B.h2' (by omega)
    rcases q1 with q | q
    · have := leg (r := Yb + Db - PY) (g := Xb + Db - PX) hp c0 c1 s0 (by linarith) (by linarith [B.e1 q]); linarith
    · have := leg (r := Yb + Db - PY) (g := PX + p * (c + s) - Xb) hp s0 s1 c0 (by linarith) (by linarith [B.e2 q]); linarith
  · by_contra q
    have q' : (eb = 1 ∨ eb = 3) ∧ ¬ ha = 0 := by tauto
    obtain ⟨q1, q2⟩ := q'
    have a0 := A.h0' q2
    have hv := B.e0 (by omega)
    have dy := B.v0' (by omega); have dy' := B.v2' (by omega)
    rcases q1 with q | q
    · have := leg (r := Xb + Db - PX) (g := Yb + Db - PY) hp s0 s1 c0 (by linarith) (by linarith [B.e1 q]); linarith
    · have := leg (r := Xb + Db - PX) (g := PY + p * (c + s) - Yb) hp c0 c1 s0 (by linarith) (by linarith [B.e3 q]); linarith
  · by_contra q
    have q' : (ea = 2 ∨ ea = 4) ∧ ¬ hb = 2 := by tauto
    obtain ⟨q1, q2⟩ := q'
    have a0 := B.h2' q2
    have hv := A.e0 (by omega)
    have dy := A.v0' (by omega); have dy' := A.v2' (by omega)
    rcases q1 with q | q
    · have := leg (r := PX + p * (c + s) - Xa) (g := Ya + Da - PY) hp c0 c1 s0 (by linarith) (by linarith [A.e2 q]); linarith
    · have := leg (r := PX + p * (c + s) - Xa) (g := PY + p * (c + s) - Ya) hp s0 s1 c0 (by linarith) (by linarith [A.e4 q]); linarith
  · by_contra q
    have q' : adj = true ∧ ((ea = 1 ∧ eb = 4) ∨ (ea = 3 ∧ eb = 2)) := by
      cases adj
      · exact absurd (.inl rfl) q
      · exact ⟨rfl, by tauto⟩
    obtain ⟨q0, q1⟩ := q'
    have G := gap q0
    rcases q1 with ⟨q1, q2⟩ | ⟨q1, q2⟩
    · have a1 := A.e1 q1; have b1 := B.e4 q2
      have g1 := mul_pos (sub_pos.2 G) c0; have g2 := mul_pos (sub_pos.2 o2) s0
      linarith
    · have a1 := A.e3 q1; have b1 := B.e2 q2
      have g1 := mul_pos (sub_pos.2 G) s0; have g2 := mul_pos (sub_pos.2 o1) c0
      linarith

/-- the role of a square towards the corner (fx, fy) of P's box -/
def Role (fx fy : Bool) (X Y D PX PY p c s : ℝ) : Prop :=
  (if fx then PX + p * (c + s) ≤ X else X + D ≤ PX) ∨ (if fy then PY + p * (c + s) ≤ Y else Y + D ≤ PY) ∨ At fx fy PX PY p c s X Y D

theorem role_sem {t : ℕ} {X Y D PX PY p c s : ℝ} (S : Sem (h t) (v t) (e t) X Y D PX PY p c s) (fx fy : Bool) (r : role fx fy t = true) : Role fx fy X Y D PX PY p c s := by
  unfold role at r
  simp only [Bool.or_eq_true, beq_iff_eq] at r
  unfold Role At depth
  rcases r with (r | r) | r
  · left; cases fx <;> simp at r ⊢; exacts [S.h0 r, S.h2 r]
  · right; left; cases fy <;> simp at r ⊢; exacts [S.v0 r, S.v2 r]
  · right; right
    cases fx <;> cases fy <;> simp at r ⊢
    exacts [S.e1 r, S.e3 r, S.e2 r, S.e4 r]

theorem has_type {X Y D PX PY p c s : ℝ} (hh : Outside PX PY (p * (c + s)) X Y D ∨ ∃ fx fy, At fx fy PX PY p c s X Y D) (D0 : 0 < D) (w0 : 0 < p * (c + s)) :
    ∃ t < 12, Sem (h t) (v t) (e t) X Y D PX PY p c s := by
  have mk : ∀ t < 12, e t = 0 → (h t = 0 ↔ X + D ≤ PX) → (h t = 2 ↔ PX + p * (c + s) ≤ X) → (v t = 0 ↔ Y + D ≤ PY) → (v t = 2 ↔ PY + p * (c + s) ≤ Y) →
      ∃ t < 12, Sem (h t) (v t) (e t) X Y D PX PY p c s := by
    intro t ht he a b a' b'
    refine ⟨t, ht, ⟨a.1, fun n => not_le.1 fun q => n (a.2 q), b.1, fun n => not_le.1 fun q => n (b.2 q), a'.1, fun n => not_le.1 fun q => n (a'.2 q), b'.1, fun n => not_le.1 fun q => n (b'.2 q), ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      rw [he] <;> intro q <;> simp at q
  have num : ∀ {A B : Prop}, ¬ (A ∧ B) → ∃ n ≤ 2, (n = 0 ↔ A) ∧ (n = 2 ↔ B) := by
    intro A B n
    by_cases hA : A
    · exact ⟨0, by norm_num, by simp [hA], by simp; exact fun hB => n ⟨hA, hB⟩⟩
    · by_cases hB : B
      · exact ⟨2, by norm_num, by simp [hA], by simp [hB]⟩
      · exact ⟨1, by norm_num, by simp [hA], by simp [hB]⟩
  obtain ⟨m, m2, a1, a2⟩ := num (A := X + D ≤ PX) (B := PX + p * (c + s) ≤ X) (fun q => by linarith [q.1, q.2])
  obtain ⟨n, n2, b1, b2⟩ := num (A := Y + D ≤ PY) (B := PY + p * (c + s) ≤ Y) (fun q => by linarith [q.1, q.2])
  interval_cases m <;> interval_cases n
  · exact mk 0 (by norm_num) rfl a1 a2 b1 b2
  · exact mk 3 (by norm_num) rfl a1 a2 b1 b2
  · exact mk 6 (by norm_num) rfl a1 a2 b1 b2
  · exact mk 1 (by norm_num) rfl a1 a2 b1 b2
  · have x0 : ¬ X + D ≤ PX := fun q => absurd (a1.2 q) (by norm_num)
    have x2 : ¬ PX + p * (c + s) ≤ X := fun q => absurd (a2.2 q) (by norm_num)
    have y0 : ¬ Y + D ≤ PY := fun q => absurd (b1.2 q) (by norm_num)
    have y2 : ¬ PY + p * (c + s) ≤ Y := fun q => absurd (b2.2 q) (by norm_num)
    rcases hh with (q | q | q | q) | ⟨fx, fy, q⟩
    · exact absurd q x0
    · exact absurd q x2
    · exact absurd q y0
    · exact absurd q y2
    · have mk' : ∀ t < 12, h t = 1 → v t = 1 → (e t = 1 → At false false PX PY p c s X Y D) → (e t = 2 → At true false PX PY p c s X Y D) → (e t = 3 → At false true PX PY p c s X Y D) →
          (e t = 4 → At true true PX PY p c s X Y D) → ∃ t < 12, Sem (h t) (v t) (e t) X Y D PX PY p c s := by
        intro t ht h1 v1 q1 q2 q3 q4
        simp only [At, depth, Bool.xor_self, Bool.false_xor, Bool.xor_false, Bool.false_eq_true, ite_false, ite_true] at q1 q2 q3 q4
        exact ⟨t, ht, ⟨by rw [h1]; simp, fun _ => not_le.1 x0, by rw [h1]; simp, fun _ => not_le.1 x2, by rw [v1]; simp, fun _ => not_le.1 y0, by rw [v1]; simp, fun _ => not_le.1 y2, fun _ => ⟨h1, v1⟩, q1, q2, q3, q4⟩⟩
      cases fx <;> cases fy
      · exact mk' 4 (by norm_num) rfl rfl (fun _ => q) (by simp [e]) (by simp [e]) (by simp [e])
      · exact mk' 10 (by norm_num) rfl rfl (by simp [e]) (by simp [e]) (fun _ => q) (by simp [e])
      · exact mk' 9 (by norm_num) rfl rfl (by simp [e]) (fun _ => q) (by simp [e]) (by simp [e])
      · exact mk' 11 (by norm_num) rfl rfl (by simp [e]) (by simp [e]) (by simp [e]) (fun _ => q)
  · exact mk 7 (by norm_num) rfl a1 a2 b1 b2
  · exact mk 2 (by norm_num) rfl a1 a2 b1 b2
  · exact mk 5 (by norm_num) rfl a1 a2 b1 b2
  · exact mk 8 (by norm_num) rfl a1 a2 b1 b2

theorem e_le (t : ℕ) (ht : t < 12) : e t ≤ 4 := by interval_cases t <;> decide

theorem r3_eq (a b c : ℕ) (hb : b < 12) (hc : c < 12) : r3 (144 * a + 12 * b + c) 0 = a ∧ r3 (144 * a + 12 * b + c) 1 = b ∧ r3 (144 * a + 12 * b + c) 2 = c := by
  unfold r3; refine ⟨?_, ?_, ?_⟩ <;> simp <;> omega

/-- **Lemma 23.** A 3 × 3 table of upright squares and P: if every gap between neighbours is below p and all sides are above p, there is a crossing (r, k) at which
the four squares have the roles lower left, lower right, upper left, upper right. -/
theorem crossing {X Y D : Fin 3 → Fin 3 → ℝ} {PX PY p c s : ℝ} (hp : 0 < p) (c0 : 0 < c) (s0 : 0 < s) (h1 : c ^ 2 + s ^ 2 = 1)
    (enter : ∀ i j, Outside PX PY (p * (c + s)) (X i j) (Y i j) (D i j) ∨ ∃ fx fy, At fx fy PX PY p c s (X i j) (Y i j) (D i j))
    (hD : ∀ i j, p < D i j)
    (rw' : ∀ i j j', j < j' → X i j + D i j ≤ X i j') (cl : ∀ i i' j, i < i' → Y i j + D i j ≤ Y i' j)
    (oy : ∀ i j j', Y i j < Y i j' + D i j') (ox : ∀ i i' j, X i j < X i' j + D i' j)
    (gx : ∀ i, X i 1 - (X i 0 + D i 0) < p ∧ X i 2 - (X i 1 + D i 1) < p) (gy : ∀ j, Y 1 j - (Y 0 j + D 0 j) < p ∧ Y 2 j - (Y 1 j + D 1 j) < p) :
    ∃ r ≤ 3, ∃ k ≤ 3, ∀ i j : Fin 3,
      (i.1 + 1 = r → j.1 + 1 = k → Role false false (X i j) (Y i j) (D i j) PX PY p c s) ∧
      (i.1 + 1 = r → j.1 = k → Role true false (X i j) (Y i j) (D i j) PX PY p c s) ∧
      (i.1 = r → j.1 + 1 = k → Role false true (X i j) (Y i j) (D i j) PX PY p c s) ∧
      (i.1 = r → j.1 = k → Role true true (X i j) (Y i j) (D i j) PX PY p c s) := by
  have w0 : 0 < p * (c + s) := mul_pos hp (add_pos c0 s0)
  choose T hT S using fun i j => has_type (enter i j) (hp.trans (hD i j)) w0
  have h1' : s ^ 2 + c ^ 2 = 1 := by linarith
  have R : ∀ i j j' (adj : Bool), j < j' → (adj = true → X i j' - (X i j + D i j) < p) → row adj (T i j) (T i j') = true := fun i j j' adj h g =>
    rule_ok hp c0 s0 h1 (S i j) (S i j') (rw' i j j' h) (oy i j j') (oy i j' j) g (hD i j) (hD i j')
  have Cc : ∀ i i' j (adj : Bool), i < i' → (adj = true → Y i' j - (Y i j + D i j) < p) → col adj (T i j) (T i' j) = true := fun i i' j adj h g =>
    rule_ok hp s0 c0 h1' ((S i j).swap (e_le _ (hT i j))) ((S i' j).swap (e_le _ (hT i' j))) (cl i i' j h) (ox i i' j) (ox i' i j) g (hD i j) (hD i' j)
  have all12 : ∀ {f : ℕ → Bool}, (List.range 12).all f = true → ∀ t < 12, f t = true := fun h t ht => List.all_eq_true.1 h t (List.mem_range.2 ht)
  obtain ⟨N, hN⟩ : ∃ N : Fin 3 → ℕ, N = fun i => 144 * T i 0 + 12 * T i 1 + T i 2 := ⟨_, rfl⟩
  have N3 : ∀ i (j : Fin 3), r3 (N i) j.1 = T i j := by
    intro i j; rw [hN]
    obtain ⟨a, b, c⟩ := r3_eq (T i 0) (T i 1) (T i 2) (hT i 1) (hT i 2)
    fin_cases j; exacts [a, b, c]
  have inR : ∀ i, N i ∈ rows := by
    intro i
    have := all12 (all12 (all12 rows_ok _ (hT i 0)) _ (hT i 1)) _ (hT i 2)
    rw [R i 0 1 true (by decide) (fun _ => (gx i).1), R i 1 2 true (by decide) (fun _ => (gx i).2), R i 0 2 false (by decide) (by simp)] at this
    rw [hN]; simpa using this
  have inC : ∀ j, cols.testBit (144 * T 0 j + 12 * T 1 j + T 2 j) = true := by
    intro j
    have := all12 (all12 (all12 cols_ok _ (hT 0 j)) _ (hT 1 j)) _ (hT 2 j)
    rw [Cc 0 1 j true (by decide) (fun _ => (gy j).1), Cc 1 2 j true (by decide) (fun _ => (gy j).2), Cc 0 2 j false (by decide) (by simp)] at this
    simpa using this.symm
  have inC2 : ∀ j, cols2.testBit (12 * T 0 j + T 1 j) = true := by
    intro j
    have := all12 (all12 cols2_ok _ (hT 0 j)) _ (hT 1 j)
    rw [Cc 0 1 j true (by decide) (fun _ => (gy j).1)] at this
    simpa using this.symm
  have dv : ∀ i, N i / 144 = T i 0 ∧ N i / 12 % 12 = T i 1 ∧ N i % 12 = T i 2 := by
    intro i; have a := N3 i 0; have b := N3 i 1; have c := N3 i 2
    exact ⟨by simpa [r3] using a, by simpa [r3] using b, by simpa [r3] using c⟩
  have G := List.all_eq_true.1 (List.all_eq_true.1 chk_all _ (inR 0)) _ (inR 1)
  rw [(dv 0).1, (dv 0).2.1, (dv 0).2.2, (dv 1).1, (dv 1).2.1, (dv 1).2.2, inC2 0, inC2 1, inC2 2] at G
  simp only [Bool.and_self, ite_true] at G
  have G := List.all_eq_true.1 G _ (inR 2)
  rw [(dv 2).1, (dv 2).2.1, (dv 2).2.2, inC 0, inC 1, inC 2] at G
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, good, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true] at G
  obtain ⟨k, hk, G⟩ := G
  have k3 : k ≤ 3 := by simp at hk; omega
  have rb : ∀ (fx fy : Bool) (i j : Fin 3), (roleBits fx fy).testBit (T i j) = true → Role fx fy (X i j) (Y i j) (D i j) PX PY p c s := by
    intro fx fy i j h
    refine role_sem (S i j) fx fy ?_
    have q := List.all_eq_true.1 (List.all_eq_true.1 role_ok fx (by cases fx <;> simp)) fy (by cases fy <;> simp)
    have := all12 q _ (hT i j)
    rw [h] at this; simpa using this
  have L : ∀ i, lowOk (N i) k = true → ∀ j : Fin 3, (j.1 + 1 = k → Role false false (X i j) (Y i j) (D i j) PX PY p c s) ∧ (j.1 = k → Role true false (X i j) (Y i j) (D i j) PX PY p c s) := by
    intro i h j
    simp only [lowOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    refine ⟨fun q => rb _ _ _ _ ?_, fun q => rb _ _ _ _ ?_⟩
    · have := h.1.resolve_left (by omega); rw [show k - 1 = j.1 by omega, N3] at this; exact this
    · have := h.2.resolve_left (by have := j.2; omega); rw [← q, N3] at this; exact this
  have Up : ∀ i, upOk (N i) k = true → ∀ j : Fin 3, (j.1 + 1 = k → Role false true (X i j) (Y i j) (D i j) PX PY p c s) ∧ (j.1 = k → Role true true (X i j) (Y i j) (D i j) PX PY p c s) := by
    intro i h j
    simp only [upOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    refine ⟨fun q => rb _ _ _ _ ?_, fun q => rb _ _ _ _ ?_⟩
    · have := h.1.resolve_left (by omega); rw [show k - 1 = j.1 by omega, N3] at this; exact this
    · have := h.2.resolve_left (by have := j.2; omega); rw [← q, N3] at this; exact this
  rcases G with ((G | G) | G) | G
  · refine ⟨0, by norm_num, k, k3, fun i j => ⟨fun q => by omega, fun q => by omega, fun q => ?_, fun q => ?_⟩⟩ <;>
      (have : i = 0 := Fin.ext q; subst this)
    exacts [(Up 0 G j).1, (Up 0 G j).2]
  · refine ⟨1, by norm_num, k, k3, fun i j => ⟨fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_⟩⟩
    · have : i = 0 := Fin.ext (by simpa using q); subst this; exact (L 0 G.1 j).1
    · have : i = 0 := Fin.ext (by simpa using q); subst this; exact (L 0 G.1 j).2
    · have : i = 1 := Fin.ext q; subst this; exact (Up 1 G.2 j).1
    · have : i = 1 := Fin.ext q; subst this; exact (Up 1 G.2 j).2
  · refine ⟨2, by norm_num, k, k3, fun i j => ⟨fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_⟩⟩
    · have : i = 1 := Fin.ext (by simpa using q); subst this; exact (L 1 G.1 j).1
    · have : i = 1 := Fin.ext (by simpa using q); subst this; exact (L 1 G.1 j).2
    · have : i = 2 := Fin.ext q; subst this; exact (Up 2 G.2 j).1
    · have : i = 2 := Fin.ext q; subst this; exact (Up 2 G.2 j).2
  · refine ⟨3, by norm_num, k, k3, fun i j => ⟨fun q => ?_, fun q => ?_, fun q => by have := i.2; omega, fun q => by have := i.2; omega⟩⟩
    · have : i = 2 := Fin.ext (by simpa using q); subst this; exact (L 2 G j).1
    · have : i = 2 := Fin.ext (by simpa using q); subst this; exact (L 2 G j).2

#print axioms crossing
end F10
