/- From open squares in the plane to the coordinates used in the other files. -/
import F10.Corners
import Mathlib.Analysis.LocallyConvex.Separation
namespace F10
open Finset
variable {ι : Type}

/-- The open square with centre `(x, y)`, side `s` and sides parallel to the unit vectors `(c, n)` and `(-n, c)`. -/
def openSquare (x y s c n : ℝ) : Set (ℝ × ℝ) :=
  {p | |(p.1 - x) * c + (p.2 - y) * n| < s / 2 ∧ |(p.2 - y) * c - (p.1 - x) * n| < s / 2}

theorem openSquare_open (x y s c n : ℝ) : IsOpen (openSquare x y s c n) := by
  unfold openSquare
  exact IsOpen.and (isOpen_lt (by fun_prop) continuous_const) (isOpen_lt (by fun_prop) continuous_const)

theorem openSquare_convex (x y s c n : ℝ) : Convex ℝ (openSquare x y s c n) := by
  intro p hp q hq a b ha hb hab
  obtain ⟨p1, p2⟩ := hp; obtain ⟨q1, q2⟩ := hq
  rw [abs_lt] at p1 p2 q1 q2
  have hb' : b = 1 - a := by linarith
  subst hb'
  have key : ∀ P Q M : ℝ, P < M → Q < M → a * P + (1 - a) * Q < M := by
    intro P Q M h1 h2
    rcases ha.lt_or_eq with g | g
    · have := mul_lt_mul_of_pos_left h1 g; have := mul_le_mul_of_nonneg_left h2.le hb; linarith
    · rw [← g]; linarith
  refine ⟨?_, ?_⟩ <;> rw [abs_lt] <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> constructor
  · have := key _ _ _ (show -((p.1 - x) * c + (p.2 - y) * n) < s / 2 by linarith) (show -((q.1 - x) * c + (q.2 - y) * n) < s / 2 by linarith); linarith
  · have := key _ _ _ p1.2 q1.2; linarith
  · have := key _ _ _ (show -((p.2 - y) * c - (p.1 - x) * n) < s / 2 by linarith) (show -((q.2 - y) * c - (q.1 - x) * n) < s / 2 by linarith); linarith
  · have := key _ _ _ p2.2 q2.2; linarith

/-- the direction may be turned by a right angle until both coordinates are nonnegative -/
theorem fold (x y s c n : ℝ) (h : c ^ 2 + n ^ 2 = 1) :
    ∃ c' n', 0 ≤ c' ∧ 0 ≤ n' ∧ c' ^ 2 + n' ^ 2 = 1 ∧ openSquare x y s c n = openSquare x y s c' n' := by
  have turn : ∀ c n : ℝ, openSquare x y s c n = openSquare x y s n (-c) := by
    intro c n
    ext p
    unfold openSquare
    simp only [Set.mem_ofPred_eq]
    have e1 : (p.1 - x) * n + (p.2 - y) * -c = -((p.2 - y) * c - (p.1 - x) * n) := by ring
    have e2 : (p.2 - y) * n - (p.1 - x) * -c = (p.1 - x) * c + (p.2 - y) * n := by ring
    rw [e1, e2, abs_neg]; exact and_comm
  rcases le_total 0 c with hc | hc <;> rcases le_total 0 n with hn | hn
  · exact ⟨c, n, hc, hn, h, rfl⟩
  · refine ⟨-n, c, by linarith, hc, by linarith, ?_⟩
    rw [turn c n, turn n (-c), turn (-c) (-n), neg_neg]
  · exact ⟨n, -c, hn, by linarith, by linarith, turn c n⟩
  · refine ⟨-c, -n, by linarith, by linarith, by linarith, ?_⟩
    rw [turn c n, turn n (-c)]

theorem limit {A B M : ℝ} (h : ∀ t : ℝ, 0 < t → t < 1 → A + t * B ≤ M) : A + B ≤ M := by
  by_contra g; rw [not_le] at g
  rcases le_total B 0 with hB | hB
  · have := h (1/2) (by norm_num) (by norm_num); linarith
  · have hd : 0 < A + B - M := by linarith
    have hq : 0 < 2 * (B + (A + B - M)) := by linarith
    obtain ⟨r, hr⟩ : ∃ r, r = (A + B - M) / (2 * (B + (A + B - M))) := ⟨_, rfl⟩
    have r0 : 0 < r := by rw [hr]; exact div_pos hd hq
    have r1 : r ≤ 1/2 := by rw [hr, div_le_iff₀ hq]; linarith
    have e : r * (2 * (B + (A + B - M))) = A + B - M := by rw [hr]; field_simp
    have := h (1 - r) (by linarith) (by linarith)
    have := mul_pos r0 hd
    linarith

/-- the four vertices, scaled towards the centre, lie in the open square -/
theorem mem_scaled {x y s c n t a b : ℝ} (hs : 0 < s) (h : c ^ 2 + n ^ 2 = 1) (t0 : 0 < t) (t1 : t < 1) (ha : |a| = 1) (hb : |b| = 1) :
    (x + t * (s / 2 * (a * c - b * n)), y + t * (s / 2 * (a * n + b * c))) ∈ openSquare x y s c n := by
  have e1 : (x + t * (s / 2 * (a * c - b * n)) - x) * c + (y + t * (s / 2 * (a * n + b * c)) - y) * n = t * (s / 2) * a := by
    have : (x + t * (s / 2 * (a * c - b * n)) - x) * c + (y + t * (s / 2 * (a * n + b * c)) - y) * n = t * (s / 2) * a * (c ^ 2 + n ^ 2) := by ring
    rw [this, h, mul_one]
  have e2 : (y + t * (s / 2 * (a * n + b * c)) - y) * c - (x + t * (s / 2 * (a * c - b * n)) - x) * n = t * (s / 2) * b := by
    have : (y + t * (s / 2 * (a * n + b * c)) - y) * c - (x + t * (s / 2 * (a * c - b * n)) - x) * n = t * (s / 2) * b * (c ^ 2 + n ^ 2) := by ring
    rw [this, h, mul_one]
  have p : 0 < t * (s / 2) := by positivity
  have q : t * (s / 2) < s / 2 := by have := mul_lt_mul_of_pos_right t1 (show 0 < s / 2 by linarith); linarith
  refine ⟨?_, ?_⟩
  · show |_| < _
    rw [e1, abs_mul, ha, abs_of_pos p]; linarith
  · show |_| < _
    rw [e2, abs_mul, hb, abs_of_pos p]; linarith


/-- One square P with centre (x₀, y₀), side p and sides parallel to (c, s) and (-s, c), where c, s > 0, and upright squares with centres (x i, y i) and sides d i.
All squares are open, lie in the unit square, and no two have a common point. -/
structure OneTilted (x y d : ι → ℝ) (x₀ y₀ p c s : ℝ) : Prop where
  hp : 0 < p
  hc : 0 < c
  hs : 0 < s
  unit : c ^ 2 + s ^ 2 = 1
  hd : ∀ i, 0 < d i
  insideP : ∀ q ∈ openSquare x₀ y₀ p c s, 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1
  inside : ∀ i, ∀ q ∈ openSquare (x i) (y i) (d i) 1 0, 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1
  disj : ∀ i j, i ≠ j → Disjoint (openSquare (x i) (y i) (d i) 1 0) (openSquare (x j) (y j) (d j) 1 0)
  disjP : ∀ i, Disjoint (openSquare (x i) (y i) (d i) 1 0) (openSquare x₀ y₀ p c s)

/-- the box of P: the smallest open upright square that contains P -/
def box (x₀ y₀ p c s : ℝ) : Set (ℝ × ℝ) := openSquare x₀ y₀ (p * (c + s)) 1 0

theorem bounds {x y s c n : ℝ} (hs : 0 < s) (h : c ^ 2 + n ^ 2 = 1) (hc : 0 ≤ c) (hn : 0 ≤ n)
    (inside : ∀ q ∈ openSquare x y s c n, 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1) :
    0 ≤ x - s * (c + n) / 2 ∧ x + s * (c + n) / 2 ≤ 1 ∧ 0 ≤ y - s * (c + n) / 2 ∧ y + s * (c + n) / 2 ≤ 1 := by
  have one : |(1:ℝ)| = 1 := abs_one
  have mone : |(-1:ℝ)| = 1 := by rw [abs_neg, abs_one]
  have a1 := limit (A := -x) (B := s / 2 * (c + n)) (M := 0) (fun t t0 t1 => by
    have := (inside _ (mem_scaled hs h t0 t1 mone one)).1; simp only at this; linarith)
  have a2 := limit (A := x) (B := s / 2 * (c + n)) (M := 1) (fun t t0 t1 => by
    have := (inside _ (mem_scaled hs h t0 t1 one mone)).2.1; simp only at this; linarith)
  have a3 := limit (A := -y) (B := s / 2 * (c + n)) (M := 0) (fun t t0 t1 => by
    have := (inside _ (mem_scaled hs h t0 t1 mone mone)).2.2.1; simp only at this; linarith)
  have a4 := limit (A := y) (B := s / 2 * (c + n)) (M := 1) (fun t t0 t1 => by
    have := (inside _ (mem_scaled hs h t0 t1 one one)).2.2.2; simp only at this; linarith)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem mem_upright {x y d : ℝ} {q : ℝ × ℝ} : q ∈ openSquare x y d 1 0 ↔ (x - d / 2 < q.1 ∧ q.1 < x + d / 2) ∧ (y - d / 2 < q.2 ∧ q.2 < y + d / 2) := by
  unfold openSquare
  simp only [Set.mem_ofPred_eq, mul_one, mul_zero, add_zero, sub_zero, abs_lt]
  constructor <;> rintro ⟨⟨a, b⟩, c, e⟩ <;> exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem overlap {a b a' b' : ℝ} (h : a < b) (h' : a' < b') : (b ≤ a' ∨ b' ≤ a) ∨ ∃ t, a < t ∧ t < b ∧ a' < t ∧ t < b' := by
  by_cases g : b ≤ a' ∨ b' ≤ a
  · exact .inl g
  · rw [not_or, not_le, not_le] at g
    obtain ⟨t, t1, t2⟩ := exists_between (show max a a' < min b b' from max_lt (lt_min h g.2) (lt_min g.1 h'))
    rw [max_lt_iff] at t1; rw [lt_min_iff] at t2
    exact .inr ⟨t, t1.1, t2.1, t1.2, t2.2⟩

/-- disjoint upright open squares are separated on an axis -/
theorem upright_sep {x y d x' y' d' : ℝ} (hd : 0 < d) (hd' : 0 < d') (h : Disjoint (openSquare x y d 1 0) (openSquare x' y' d' 1 0)) :
    (x + d / 2 ≤ x' - d' / 2 ∨ x' + d' / 2 ≤ x - d / 2) ∨ (y + d / 2 ≤ y' - d' / 2 ∨ y' + d' / 2 ≤ y - d / 2) := by
  rcases overlap (show x - d / 2 < x + d / 2 by linarith) (show x' - d' / 2 < x' + d' / 2 by linarith) with g | ⟨t, t1, t2, t3, t4⟩
  · exact .inl g
  rcases overlap (show y - d / 2 < y + d / 2 by linarith) (show y' - d' / 2 < y' + d' / 2 by linarith) with g | ⟨r, r1, r2, r3, r4⟩
  · exact .inr g
  have m1 : (t, r) ∈ openSquare x y d 1 0 := mem_upright.2 ⟨⟨t1, t2⟩, r1, r2⟩
  have m2 : (t, r) ∈ openSquare x' y' d' 1 0 := mem_upright.2 ⟨⟨t3, t4⟩, r3, r4⟩
  exact (Set.disjoint_left.1 h m1 m2).elim

section
variable {x y d : ι → ℝ} {x₀ y₀ p c s : ℝ}

theorem OneTilted.uprights (H : OneTilted x y d x₀ y₀ p c s) : Uprights (fun i => x i - d i / 2) (fun i => y i - d i / 2) d := by
  have b := fun i => bounds (H.hd i) (show (1:ℝ) ^ 2 + 0 ^ 2 = 1 by norm_num) zero_le_one le_rfl (H.inside i)
  refine ⟨H.hd, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · have := (b i).1; linarith
  · have := (b i).2.1; linarith
  · have := (b i).2.2.1; linarith
  · have := (b i).2.2.2; linarith
  · rcases upright_sep (H.hd i) (H.hd j) (H.disj i j hij) with (h | h) | (h | h)
    exacts [.inl (.inl (by linarith)), .inl (.inr (by linarith)), .inr (.inl (by linarith)), .inr (.inr (by linarith))]

theorem outside_of_disjoint {x y d x₀ y₀ w : ℝ} (hd : 0 < d) (hw : 0 < w) (h : Disjoint (openSquare x y d 1 0) (openSquare x₀ y₀ w 1 0)) :
    Outside (x₀ - w / 2) (y₀ - w / 2) w (x - d / 2) (y - d / 2) d := by
  rcases upright_sep hd hw h with (h | h) | (h | h)
  exacts [.inl (by linarith), .inr (.inl (by linarith)), .inr (.inr (.inl (by linarith))), .inr (.inr (.inr (by linarith)))]

/-- separation in one quadrant of directions -/
theorem sep_quad {α β r g A B : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (hab : α ≠ 0 ∨ β ≠ 0) (hA : 0 < A) (hB : 0 < B)
    (h1 : α * r + β * g ≤ β * B) (h2 : α * r + β * g ≤ α * A) : r ≤ 0 ∨ g ≤ 0 ∨ r * B + g * A ≤ A * B := by
  by_contra q
  rw [not_or, not_or, not_le, not_le, not_le] at q
  obtain ⟨r0, g0, q⟩ := q
  rcases ha.eq_or_lt with a0 | a0
  · subst a0
    have b0 : 0 < β := lt_of_le_of_ne hb (by rcases hab with h | h; exacts [absurd rfl h, Ne.symm h])
    have := mul_pos b0 g0; linarith
  rcases hb.eq_or_lt with b0 | b0
  · subst b0; have := mul_pos a0 r0; linarith
  have e1 : β * g ≤ α * (A - r) := by linarith
  have e2 : α * r ≤ β * (B - g) := by linarith
  have f1 : 0 < A - r := by
    by_contra h
    have := mul_nonneg a0.le (show 0 ≤ -(A - r) by linarith)
    have := mul_pos b0 g0; linarith
  have e3 := mul_le_mul e1 e2 (mul_pos a0 r0).le (mul_pos a0 f1).le
  have ab := mul_pos a0 b0
  have e4 : (α * β) * (g * r) ≤ (α * β) * ((A - r) * (B - g)) := by linarith
  have := le_of_mul_le_mul_left e4 ab
  linarith

/-- An upright square disjoint from P lies outside the box or enters it at one corner. -/
theorem OneTilted.enters (H : OneTilted x y d x₀ y₀ p c s) (i : ι) :
    Outside (x₀ - p * (c + s) / 2) (y₀ - p * (c + s) / 2) (p * (c + s)) (x i - d i / 2) (y i - d i / 2) (d i) ∨
    ∃ fx fy, At fx fy (x₀ - p * (c + s) / 2) (y₀ - p * (c + s) / 2) p c s (x i - d i / 2) (y i - d i / 2) (d i) := by
  obtain ⟨f, u, hf, hg⟩ := geometric_hahn_banach_open_open (openSquare_convex (x i) (y i) (d i) 1 0) (openSquare_open _ _ _ _ _)
    (openSquare_convex x₀ y₀ p c s) (openSquare_open _ _ _ _ _) (H.disjP i)
  have one : |(1:ℝ)| = 1 := abs_one
  have mone : |(-1:ℝ)| = 1 := by rw [abs_neg, abs_one]
  have lin : ∀ p : ℝ × ℝ, f p = f (1, 0) * p.1 + f (0, 1) * p.2 := by
    intro p
    have : p = p.1 • ((1:ℝ), (0:ℝ)) + p.2 • ((0:ℝ), (1:ℝ)) := by ext <;> simp
    conv_lhs => rw [this, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]; ring
  have cen : ∀ {x y s c n : ℝ}, 0 < s → (x, y) ∈ openSquare x y s c n := by
    intro x y s c n hs; unfold openSquare; simp; linarith
  have h1 : (1:ℝ) ^ 2 + 0 ^ 2 = 1 := by norm_num
  have up : ∀ a b : ℝ, |a| = 1 → |b| = 1 → f (1, 0) * (x i + d i / 2 * a) + f (0, 1) * (y i + d i / 2 * b) ≤ u := by
    intro a b ha hb
    have := limit (A := f (1, 0) * x i + f (0, 1) * y i) (B := f (1, 0) * (d i / 2 * a) + f (0, 1) * (d i / 2 * b)) (M := u)
      (fun t t0 t1 => by have := hf _ (mem_scaled (H.hd i) h1 t0 t1 ha hb); rw [lin] at this; simp only at this; linarith)
    linarith
  have lo : ∀ a b : ℝ, |a| = 1 → |b| = 1 → u ≤ f (1, 0) * (x₀ + p / 2 * (a * c - b * s)) + f (0, 1) * (y₀ + p / 2 * (a * s + b * c)) := by
    intro a b ha hb
    have := limit (A := -(f (1, 0) * x₀ + f (0, 1) * y₀)) (B := -(f (1, 0) * (p / 2 * (a * c - b * s)) + f (0, 1) * (p / 2 * (a * s + b * c)))) (M := -u)
      (fun t t0 t1 => by have := hg _ (mem_scaled H.hp H.unit t0 t1 ha hb); rw [lin] at this; simp only at this; linarith)
    linarith
  have hab : f (1, 0) ≠ 0 ∨ f (0, 1) ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    have a1 := hf _ (cen (H.hd i)); have a2 := hg _ (cen H.hp)
    rw [lin, h.1, h.2] at a1 a2; linarith
  generalize f (1, 0) = α at *
  generalize f (0, 1) = β at *
  have u0 := up (-1) (-1) mone mone; have u1 := up 1 (-1) one mone; have u2 := up 1 1 one one; have u3 := up (-1) 1 mone one
  have l0 := lo (-1) (-1) mone mone; have l1 := lo 1 (-1) one mone; have l2 := lo 1 1 one one; have l3 := lo (-1) 1 mone one
  have hS := mul_pos H.hp H.hs
  have hC := mul_pos H.hp H.hc
  unfold Outside
  rcases le_total 0 α with ha | ha <;> rcases le_total 0 β with hb | hb
  · rcases sep_quad (r := x i + d i / 2 - (x₀ - p * (c + s) / 2)) (g := y i + d i / 2 - (y₀ - p * (c + s) / 2)) ha hb hab hS hC (by linarith) (by linarith) with h | h | h
    · left; left; linarith
    · left; right; right; left; linarith
    · right; refine ⟨false, false, ?_⟩
      simp only [At, depth, Bool.xor_self, Bool.false_eq_true, ite_false]
      refine le_of_mul_le_mul_left ?_ H.hp; linarith
  · rcases sep_quad (r := x i + d i / 2 - (x₀ - p * (c + s) / 2)) (g := (y₀ + p * (c + s) / 2) - (y i - d i / 2)) ha (neg_nonneg.2 hb) (hab.imp id neg_ne_zero.2) hC hS (by linarith) (by linarith) with h | h | h
    · left; left; linarith
    · left; right; right; right; linarith
    · right; refine ⟨false, true, ?_⟩
      simp only [At, depth, Bool.false_xor, Bool.false_eq_true, ite_false, ite_true]
      refine le_of_mul_le_mul_left ?_ H.hp; linarith
  · rcases sep_quad (r := (x₀ + p * (c + s) / 2) - (x i - d i / 2)) (g := y i + d i / 2 - (y₀ - p * (c + s) / 2)) (neg_nonneg.2 ha) hb (hab.imp neg_ne_zero.2 id) hC hS (by linarith) (by linarith) with h | h | h
    · left; right; left; linarith
    · left; right; right; left; linarith
    · right; refine ⟨true, false, ?_⟩
      simp only [At, depth, Bool.xor_false, Bool.false_eq_true, ite_false, ite_true]
      refine le_of_mul_le_mul_left ?_ H.hp; linarith
  · rcases sep_quad (r := (x₀ + p * (c + s) / 2) - (x i - d i / 2)) (g := (y₀ + p * (c + s) / 2) - (y i - d i / 2)) (neg_nonneg.2 ha) (neg_nonneg.2 hb) (hab.imp neg_ne_zero.2 neg_ne_zero.2) hS hC (by linarith) (by linarith) with h | h | h
    · left; right; left; linarith
    · left; right; right; right; linarith
    · right; refine ⟨true, true, ?_⟩
      simp only [At, depth, Bool.xor_self, Bool.false_eq_true, ite_false, ite_true]
      refine le_of_mul_le_mul_left ?_ H.hp; linarith
end
end F10
