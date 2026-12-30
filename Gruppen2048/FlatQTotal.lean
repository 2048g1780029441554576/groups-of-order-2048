module

public import Gruppen2048.FlatQOdd
public import Gruppen2048.FlatQEven
public import Gruppen2048.FlatTargets

/-! Größen der beiden endlichen Parameterlisten nach der Reduktion
auf affine Wechsel von Koeffizienten. Die Isomorphie mit dem
Gruppenkatalog ist eine eigene Aufgabe. -/

@[expose] public section

namespace Gruppen2048.Flat.Mask

def Data3 :=
  (Fin 3 × cellA) ⊕
  (Fin 7 × cellB) ⊕
  (Fin 2 × cellC) ⊕
  (Fin 4 × cellD)

theorem data3_card : Nat.card Data3 = 459 := by
  simp only [Data3,Nat.card_sum,Nat.card_prod,Nat.card_fin,countA,countB,countC,countD]

def Data4 :=
  (Fin 10 × cellE0) ⊕
  (Fin 2 × cellE1) ⊕
  (Fin 3 × cellE2) ⊕
  (Fin 2 × cellE3) ⊕
  (Fin 2 × cellE4) ⊕
  (Fin 2 × cellE5) ⊕
  (Fin 2 × cellE6) ⊕
  (Fin 2 × cellE7) ⊕
  (Fin 2 × cellE8) ⊕
  (Fin 2 × cellE9) ⊕
  (Fin 1 × cellE10)

theorem data4_card : Nat.card Data4 = 1076 := by
  simp only [Data4,Nat.card_sum,Nat.card_prod,Nat.card_fin,countE0,countE1,countE2,countE3,countE4,countE5,countE6,countE7,countE8,countE9,countE10]

end Gruppen2048.Flat.Mask
