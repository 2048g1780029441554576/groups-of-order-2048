module

public import Gruppen2048.FlatPilot
public import Gruppen2048.FlatStage
public import Gruppen2048.Pc42111BaseParents

/-! Die bereits vollständig getrennte Stufe der Ordnung 512 liefert
den zyklischen Anteil aller Profile mit d=4, e=2 und mindestens zwei
Einsen. Für Fall II bestimmt sie zunächst die Zahl bei drei Einsen. -/

@[expose] public section

namespace Gruppen2048.Flat

open PC.FourTwo

theorem cyclic42 : Nat.card (Chain.FallTypes 0 4 1) = 588 :=
  (cyclic_stage (d := 4) (k := 1) (h := 1) stage9 apart9 le_rfl all9).trans long9

theorem exact42111 : Nat.card (Labels 4 2 1) = 178 :=
  (flat_stage (d := 4) (e := 2) (h := 1) stage9 apart9 le_rfl all9).trans short9

theorem pilot : profileCount [4,2,1,1,1,1,1] = 588 + Nat.card (Labels 4 2 3) := by
  rw [pilot_sum,cyclic42]

theorem pilot_iff : profileCount [4,2,1,1,1,1,1] = 766 ↔
    Nat.card (Labels 4 2 3) = Nat.card (Labels 4 2 1) := by
  rw [pilot,exact42111]
  omega

end Gruppen2048.Flat
