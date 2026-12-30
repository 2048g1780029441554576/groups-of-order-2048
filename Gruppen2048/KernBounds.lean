module

public import Gruppen2048.KernTestData

/-! Mit kerntest.py erzeugt. -/

@[expose] public section

namespace Gruppen2048.Binary

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem sub_bound4 : ∀ s ∈ sub4, s.length = 10 ∧ ∀ x ∈ s, x < 2 ^ 10 := by decide +kernel

theorem sub_bound5 : ∀ s ∈ sub5, s.length = 15 ∧ ∀ x ∈ s, x < 2 ^ 15 := by decide +kernel

theorem sub_bound6 : ∀ s ∈ sub6, s.length = 21 ∧ ∀ x ∈ s, x < 2 ^ 21 := by decide +kernel

theorem sub_bound7 : ∀ s ∈ sub7, s.length = 28 ∧ ∀ x ∈ s, x < 2 ^ 28 := by decide +kernel

theorem sub_bound8 : ∀ s ∈ sub8, s.length = 36 ∧ ∀ x ∈ s, x < 2 ^ 36 := by decide +kernel

theorem sub_bound9 : ∀ s ∈ sub9, s.length = 45 ∧ ∀ x ∈ s, x < 2 ^ 45 := by decide +kernel

theorem shifts_bound46 : ∀ t ∈ shifts46, t.length = 6 ∧ ∀ x ∈ t, x < 2 ^ (10*(6-1)+1) := by decide +kernel

theorem shifts_bound47 : ∀ t ∈ shifts47, t.length = 7 ∧ ∀ x ∈ t, x < 2 ^ (10*(7-1)+1) := by decide +kernel

theorem shifts_bound55 : ∀ t ∈ shifts55, t.length = 5 ∧ ∀ x ∈ t, x < 2 ^ (15*(5-1)+1) := by decide +kernel

theorem shifts_bound56 : ∀ t ∈ shifts56, t.length = 6 ∧ ∀ x ∈ t, x < 2 ^ (15*(6-1)+1) := by decide +kernel

theorem shifts_bound64 : ∀ t ∈ shifts64, t.length = 4 ∧ ∀ x ∈ t, x < 2 ^ (21*(4-1)+1) := by decide +kernel

theorem shifts_bound65 : ∀ t ∈ shifts65, t.length = 5 ∧ ∀ x ∈ t, x < 2 ^ (21*(5-1)+1) := by decide +kernel

theorem shifts_bound73 : ∀ t ∈ shifts73, t.length = 3 ∧ ∀ x ∈ t, x < 2 ^ (28*(3-1)+1) := by decide +kernel

theorem shifts_bound74 : ∀ t ∈ shifts74, t.length = 4 ∧ ∀ x ∈ t, x < 2 ^ (28*(4-1)+1) := by decide +kernel

theorem shifts_bound82 : ∀ t ∈ shifts82, t.length = 2 ∧ ∀ x ∈ t, x < 2 ^ (36*(2-1)+1) := by decide +kernel

theorem shifts_bound83 : ∀ t ∈ shifts83, t.length = 3 ∧ ∀ x ∈ t, x < 2 ^ (36*(3-1)+1) := by decide +kernel

theorem shifts_bound91 : ∀ t ∈ shifts91, t.length = 1 ∧ ∀ x ∈ t, x < 2 ^ (45*(1-1)+1) := by decide +kernel

theorem shifts_bound92 : ∀ t ∈ shifts92, t.length = 2 ∧ ∀ x ∈ t, x < 2 ^ (45*(2-1)+1) := by decide +kernel


end Gruppen2048.Binary
