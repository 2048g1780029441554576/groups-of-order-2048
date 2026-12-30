module

public import Gruppen2048.PcFastRoute
public import Gruppen2048.PcFastOrbit
public import Gruppen2048.PcFastIndex
public import Gruppen2048.PcRouteJoin

/-! Blockweise Prüfung von Bahnen und Wegen mit vorbereiteten Indizes. -/

@[expose] public section

namespace Gruppen2048.PC.Mark

variable {vs : List ℕ} {as : LineTable} {ts : List Lines} {bs : List ℕ}
    {ss s' : List Lines} {rs r' : List (List Dest)}

theorem rows_merge (h : trappedRows vs as ts ss rs = true)
    (h' : trappedRows vs as ts s' r' = true) :
    trappedRows vs as ts (ss ++ s') (rs ++ r') = true := by
  induction ss generalizing rs with
  | nil =>
    cases rs with
    | nil => exact h'
    | cons => simp [trappedRows] at h
  | cons s ss ih =>
    cases rs with
    | nil => simp [trappedRows] at h
    | cons r rs =>
      rw [trappedRows, Bool.and_eq_true] at h
      rw [List.cons_append, List.cons_append, trappedRows, Bool.and_eq_true]
      exact ⟨h.1, ih h.2⟩

theorem done_treeTrap (h : trappedRows vs as ts ts rs = true)
    (h0 : ts.any (fun s => s.all ((combos bs).tail.contains ·)) = true) :
    treeTrappedAt vs as ts bs rs = true := by
  rw [treeTrappedAt_eq, trappedAt, Bool.and_eq_true]
  exact ⟨h0, h⟩

theorem lookup_default {α : Type} (xs : List α) : LookupOf (takeIndex xs) xs :=
  fun i => takeIndex_eq xs i

end Gruppen2048.PC.Mark
