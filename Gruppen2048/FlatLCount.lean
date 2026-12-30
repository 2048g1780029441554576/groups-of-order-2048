module
public import Gruppen2048.FlatLCatalog
public import Gruppen2048.FlatQEven

@[expose] public section
namespace Gruppen2048.Flat

open Mask L
set_option maxHeartbeats 6000000
set_option Elab.async false

/-- Größe der Formbahnmenge für die jeweilige Wurzel. -/
def lSize (c : Row) : ℕ :=
  ([16, 11, 54, 32, 38, 38, 38, 29, 38, 79, 148] : List ℕ).getD (kind c).val 0

theorem lCells (c : Row) : Nat.card (Row.Cell c) = lSize c := by
  fin_cases c
  · exact countE0
  · exact countE0
  · exact countE1
  · exact countE4
  · exact countE3
  · exact countE7
  · exact countE6
  · exact countE9
  · exact countE0
  · exact countE8
  · exact countE0
  · exact countE4
  · exact countE0
  · exact countE0
  · exact countE1
  · exact countE4
  · exact countE3
  · exact countE7
  · exact countE6
  · exact countE9
  · exact countE0
  · exact countE0
  · exact countE0
  · exact countE2
  · exact countE2
  · exact countE8
  · exact countE2
  · exact countE10
  · exact countE0
  · exact countE4

theorem exact521111 : Nat.card (Labels 5 2 2) = 1076 := by
  classical
  let (c : Row) : Fintype (Row.Cell c) := Fintype.ofFinite _
  rw [Row.card]
  calc
    Nat.card Row.All = ∑ c : Row, Nat.card (Row.Cell c) := by
      simp only [Row.All,Nat.card_eq_fintype_card,Fintype.card_sigma]
    _ = ∑ c : Row, lSize c := Finset.sum_congr rfl fun c _ => lCells c
    _ = 1076 := by decide +kernel

end Gruppen2048.Flat
