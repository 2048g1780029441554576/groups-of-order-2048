module
public import Gruppen2048.FlatSCatalog

@[expose] public section
namespace Gruppen2048.Flat

open Mask S

def sSize (c : Row) : ℕ :=
  if c.val < 3 then 21 else if c.val < 10 then 14 else if c.val < 12 then 39 else 55

theorem sCells (c : Row) : Nat.card (Row.Cell c) = sSize c := by
  fin_cases c
  · exact countA
  · exact countA
  · exact countA
  · exact countB
  · exact countB
  · exact countB
  · exact countB
  · exact countB
  · exact countB
  · exact countB
  · exact countC
  · exact countC
  · exact countD
  · exact countD
  · exact countD
  · exact countD

theorem exact62111 : Nat.card (Labels 6 2 1) = 459 := by
  classical
  letI (c : Row) : Fintype (Row.Cell c) := Fintype.ofFinite _
  rw [Row.card]
  calc
    Nat.card Row.All = ∑ c : Row, Nat.card (Row.Cell c) := by
      simp only [Row.All,Nat.card_eq_fintype_card,Fintype.card_sigma]
    _ = ∑ c : Row, sSize c := Finset.sum_congr rfl fun c _ => sCells c
    _ = 459 := by decide +kernel

end Gruppen2048.Flat
