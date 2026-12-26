/- Lemma 23, the finite check. A type is a number below 12. h: 0 left of the box, 2 right of it, 1 neither. v: 0 below, 2 above, 1 neither.
e: the side of P beyond which the square lies, if h = v = 1: 1 lower left, 2 lower right, 3 upper left, 4 upper right. -/
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
namespace F10.Cross

def h (t : ℕ) : ℕ := [0, 1, 2, 0, 1, 2, 0, 1, 2, 1, 1, 1].getD t 1
def v (t : ℕ) : ℕ := [0, 0, 0, 1, 1, 1, 2, 2, 2, 1, 1, 1].getD t 1
def e (t : ℕ) : ℕ := [0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 3, 4].getD t 0

/-- rules for a to the left of b in one row, in terms of (h, v, e) of a and of b -/
def rule (adj : Bool) (ha va ea hb vb eb : ℕ) : Bool :=
  !(ha == 2 && !(hb == 2)) && !(hb == 0 && !(ha == 0)) && !(va == 0 && vb == 2) && !(va == 2 && vb == 0) && !(adj && ha == 0 && hb == 2)
  && !((ea == 3 || ea == 4) && vb == 0) && !((eb == 3 || eb == 4) && va == 0) && !((ea == 1 || ea == 2) && vb == 2) && !((eb == 1 || eb == 2) && va == 2)
  && !((eb == 1 || eb == 3) && !(ha == 0)) && !((ea == 2 || ea == 4) && !(hb == 2))
  && !(adj && ((ea == 1 && eb == 4) || (ea == 3 && eb == 2)))

/-- exchange of x and y -/
def fe (n : ℕ) : ℕ := if n == 2 then 3 else if n == 3 then 2 else n

def row (adj : Bool) (a b : ℕ) : Bool := rule adj (h a) (v a) (e a) (h b) (v b) (e b)
def col (adj : Bool) (a b : ℕ) : Bool := rule adj (v a) (h a) (fe (e a)) (v b) (h b) (fe (e b))

/-- role towards the corner (fx, fy) -/
def role (fx fy : Bool) (t : ℕ) : Bool :=
  (h t == if fx then 2 else 0) || (v t == if fy then 2 else 0) || (e t == if fx then (if fy then 4 else 2) else (if fy then 3 else 1))

/-- rows (a, b, c) as numbers 144 a + 12 b + c -/
def rows : List ℕ := [0, 1, 3, 4, 9, 13, 14, 17, 21, 36, 37, 39, 40, 45, 49, 50, 53, 57, 110, 113, 157, 158, 161, 165, 170, 173, 206, 209, 254, 257, 314, 317, 350, 353, 432, 433, 435, 436, 441, 445, 446, 449, 453, 468, 469, 471, 472, 474, 475, 477, 478, 479, 481, 482, 485, 489, 507, 510, 511, 514, 515, 521, 523, 524, 527, 542, 545, 557, 559, 560, 563, 569, 572, 589, 590, 593, 597, 602, 605, 638, 641, 686, 689, 746, 749, 782, 785, 788, 821, 824, 903, 906, 907, 910, 911, 939, 942, 943, 946, 947, 953, 955, 956, 959, 989, 991, 992, 995, 1001, 1004, 1073, 1076, 1097, 1099, 1100, 1103, 1109, 1112, 1145, 1148, 1217, 1220, 1253, 1256, 1322, 1325, 1358, 1361, 1505, 1508, 1529, 1531, 1532, 1535, 1541, 1544, 1577, 1580, 1649, 1652, 1685, 1688]

/-- columns allowed by the rules, as bits -/
def cols : ℕ := 20645716327948929494335523480873710930626230942628512327000941244245924677212109847659590563342402886478413003205704460428980047490650775228666501317067091785310467105324592774738253942493205526170018893768694730579839298054210119625357715743426345281558250381777769341227157827886024865921170998507213670120219169509920651774885792310273055600787471074672754343942845554261305486525401660342413798564744410312718552840623302109203442928053398756594617998462960476813681523221917849277468769843670756748276763
def cols2 : ℕ := 2090950873781585118625313923918488475530267

theorem rows_ok : ((List.range 12).all fun a => (List.range 12).all fun b => (List.range 12).all fun c =>
    !(row true a b && row true b c && row false a c) || rows.contains (144 * a + 12 * b + c)) = true := by decide +kernel
theorem cols_ok : ((List.range 12).all fun a => (List.range 12).all fun b => (List.range 12).all fun c =>
    (col true a b && col true b c && col false a c) == cols.testBit (144 * a + 12 * b + c)) = true := by decide +kernel
theorem cols2_ok : ((List.range 12).all fun a => (List.range 12).all fun b => col true a b == cols2.testBit (12 * a + b)) = true := by decide +kernel

def roleBits (fx fy : Bool) : ℕ := match fx, fy with
  | false, false => 95 | false, true => 1481 | true, false => 807 | true, true => 2532
theorem role_ok : ([false, true].all fun fx => [false, true].all fun fy => (List.range 12).all fun t => role fx fy t == (roleBits fx fy).testBit t) = true := by decide +kernel

/-- the role at place (i, j) of the table, true outside the table; rows of the table are given as numbers -/
def r3 (n j : ℕ) : ℕ := if j == 0 then n / 144 else if j == 1 then n / 12 % 12 else n % 12
def lowOk (n c : ℕ) : Bool := (c == 0 || (roleBits false false).testBit (r3 n (c - 1))) && (c == 3 || (roleBits true false).testBit (r3 n c))
def upOk (n c : ℕ) : Bool := (c == 0 || (roleBits false true).testBit (r3 n (c - 1))) && (c == 3 || (roleBits true true).testBit (r3 n c))
def good (a b d : ℕ) : Bool := [0, 1, 2, 3].any fun c => upOk a c || (lowOk a c && upOk b c) || (lowOk b c && upOk d c) || lowOk d c

def chk (a : ℕ) : Bool :=
  rows.all fun b =>
    if cols2.testBit (12 * (a / 144) + b / 144) && cols2.testBit (12 * (a / 12 % 12) + b / 12 % 12) && cols2.testBit (12 * (a % 12) + b % 12) then
      rows.all fun d => !(cols.testBit (144 * (a / 144) + 12 * (b / 144) + d / 144) && cols.testBit (144 * (a / 12 % 12) + 12 * (b / 12 % 12) + d / 12 % 12)
        && cols.testBit (144 * (a % 12) + 12 * (b % 12) + d % 12)) || good a b d
    else true

theorem chk0 : ([0, 1, 3, 4, 9, 13, 14, 17, 21, 36, 37, 39, 40, 45, 49, 50, 53, 57] : List ℕ).all chk = true := by decide +kernel
theorem chk1 : ([110, 113, 157, 158, 161, 165, 170, 173, 206, 209, 254, 257, 314, 317, 350, 353, 432, 433] : List ℕ).all chk = true := by decide +kernel
theorem chk2 : ([435, 436, 441, 445, 446, 449, 453, 468, 469, 471, 472, 474, 475, 477, 478, 479, 481, 482] : List ℕ).all chk = true := by decide +kernel
theorem chk3 : ([485, 489, 507, 510, 511, 514, 515, 521, 523, 524, 527, 542, 545, 557, 559, 560, 563, 569] : List ℕ).all chk = true := by decide +kernel
theorem chk4 : ([572, 589, 590, 593, 597, 602, 605, 638, 641, 686, 689, 746, 749, 782, 785, 788, 821, 824] : List ℕ).all chk = true := by decide +kernel
theorem chk5 : ([903, 906, 907, 910, 911, 939, 942, 943, 946, 947, 953, 955, 956, 959, 989, 991, 992, 995] : List ℕ).all chk = true := by decide +kernel
theorem chk6 : ([1001, 1004, 1073, 1076, 1097, 1099, 1100, 1103, 1109, 1112, 1145, 1148, 1217, 1220, 1253, 1256, 1322, 1325] : List ℕ).all chk = true := by decide +kernel
theorem chk7 : ([1358, 1361, 1505, 1508, 1529, 1531, 1532, 1535, 1541, 1544, 1577, 1580, 1649, 1652, 1685, 1688] : List ℕ).all chk = true := by decide +kernel

theorem chk_all : rows.all chk = true := by
  have e : rows = ([0, 1, 3, 4, 9, 13, 14, 17, 21, 36, 37, 39, 40, 45, 49, 50, 53, 57] : List ℕ) ++ ([110, 113, 157, 158, 161, 165, 170, 173, 206, 209, 254, 257, 314, 317, 350, 353, 432, 433] : List ℕ) ++ ([435, 436, 441, 445, 446, 449, 453, 468, 469, 471, 472, 474, 475, 477, 478, 479, 481, 482] : List ℕ) ++ ([485, 489, 507, 510, 511, 514, 515, 521, 523, 524, 527, 542, 545, 557, 559, 560, 563, 569] : List ℕ) ++ ([572, 589, 590, 593, 597, 602, 605, 638, 641, 686, 689, 746, 749, 782, 785, 788, 821, 824] : List ℕ) ++ ([903, 906, 907, 910, 911, 939, 942, 943, 946, 947, 953, 955, 956, 959, 989, 991, 992, 995] : List ℕ) ++ ([1001, 1004, 1073, 1076, 1097, 1099, 1100, 1103, 1109, 1112, 1145, 1148, 1217, 1220, 1253, 1256, 1322, 1325] : List ℕ) ++ ([1358, 1361, 1505, 1508, 1529, 1531, 1532, 1535, 1541, 1544, 1577, 1580, 1649, 1652, 1685, 1688] : List ℕ) := rfl
  rw [e]; simp only [List.all_append, chk0, chk1, chk2, chk3, chk4, chk5, chk6, chk7, Bool.and_self]
end F10.Cross
