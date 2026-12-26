/- Cases may be split further: a case is settled if both options of an alternative are. -/
import F10.Tilt.Data
namespace F10.Tilt
/-- the case with these rows is settled -/
def OK (rows : List Row) : Prop := ∃ t, checkT alts11 QM t rows = true
theorem ok2 {rows : List Row} (i : ℕ) (hi : (alts11[i]?).map List.length = some 2) (h0 : OK (rows ++ pick i 0)) (h1 : OK (rows ++ pick i 1)) : OK rows := by
  obtain ⟨a, ha⟩ := h0; obtain ⟨b, hb⟩ := h1
  refine ⟨.node2 i a b, ?_⟩
  cases e : alts11[i]? with
  | none => rw [e] at hi; simp at hi
  | some l =>
    rw [e] at hi
    match l, hi with
    | [r, r'], _ =>
      simp only [pick, List.getD_eq_getElem?_getD, e, Option.getD_some, List.getElem?_cons_zero, List.getElem?_cons_succ] at ha hb
      simp only [checkT, e, ha, hb, Bool.and_self]
end F10.Tilt
