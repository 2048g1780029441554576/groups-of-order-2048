module

public import Gruppen2048.FlatCount

/-! Schnittstellen für die noch offenen Einzelzählungen.
Die Gleichungen mit der Gesamtsumme haben keine Voraussetzungen.
Die Reduktionen zeigen unter der jeweiligen Zahl des zyklischen
Teils genau die verbleibende Gleichung. -/

@[expose] public section

namespace Gruppen2048.Flat

theorem sum_521111 : profileCount [5,2,1,1,1,1] =
    Nat.card (Chain.FallTypes 0 5 1) + Nat.card (Labels 5 2 2) :=
  profile_sum 5 1 2 (by decide +kernel) (by decide +kernel)

theorem reduce_521111 (hi : Nat.card (Chain.FallTypes 0 5 1) = 2659) :
    profileCount [5,2,1,1,1,1] = 3735 ↔ Nat.card (Labels 5 2 2) = 1076 := by
  rw [sum_521111,hi]
  omega

theorem sum_62111 : profileCount [6,2,1,1,1] =
    Nat.card (Chain.FallTypes 0 6 1) + Nat.card (Labels 6 2 1) :=
  profile_sum 6 1 1 (by decide +kernel) (by decide +kernel)

theorem reduce_62111 (hi : Nat.card (Chain.FallTypes 0 6 1) = 11942) :
    profileCount [6,2,1,1,1] = 12401 ↔ Nat.card (Labels 6 2 1) = 459 := by
  rw [sum_62111,hi]
  omega

theorem sum_431111 : profileCount [4,3,1,1,1,1] =
    Nat.card (Chain.FallTypes 0 4 2) + Nat.card (Labels 4 3 2) :=
  profile_sum 4 2 2 (by decide +kernel) (by decide +kernel)

theorem reduce_431111 (hi : Nat.card (Chain.FallTypes 0 4 2) = 16672) :
    profileCount [4,3,1,1,1,1] = 52719 ↔ Nat.card (Labels 4 3 2) = 36047 := by
  rw [sum_431111,hi]
  omega

theorem sum_44111 : profileCount [4,4,1,1,1] =
    Nat.card (Chain.FallTypes 0 4 3) + Nat.card (Labels 4 4 1) :=
  profile_sum 4 3 1 (by decide +kernel) (by decide +kernel)

theorem reduce_44111 (hi : Nat.card (Chain.FallTypes 0 4 3) = 259438) :
    profileCount [4,4,1,1,1] = 510171 ↔ Nat.card (Labels 4 4 1) = 250733 := by
  rw [sum_44111,hi]
  omega

theorem sum_53111 : profileCount [5,3,1,1,1] =
    Nat.card (Chain.FallTypes 0 5 2) + Nat.card (Labels 5 3 1) :=
  profile_sum 5 2 1 (by decide +kernel) (by decide +kernel)

theorem reduce_53111 (hi : Nat.card (Chain.FallTypes 0 5 2) = 1283543) :
    profileCount [5,3,1,1,1] = 1364568 ↔ Nat.card (Labels 5 3 1) = 81025 := by
  rw [sum_53111,hi]
  omega

end Gruppen2048.Flat
