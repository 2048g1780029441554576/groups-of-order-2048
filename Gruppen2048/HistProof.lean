module

public import Gruppen2048.Distribution
public import Gruppen2048.ScalarOdd
public import Gruppen2048.Tables
public import Gruppen2048.Feasible

/-!
Numerische Überprüfung aller gewichteten Summen für die Klasse 2.
Die elf konkreten Verteilungen sind hier noch Hypothesen.
-/

@[expose] public section

namespace Gruppen2048.Binary

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem arithmetic46 : Arithmetic 4 6 14506 hist46 := by decide +kernel
theorem arithmetic47 : Arithmetic 4 7 15110 hist47 := by decide +kernel
theorem arithmetic55 : Arithmetic 5 5 384484164 hist55 := by decide +kernel
theorem arithmetic56 : Arithmetic 5 6 6519336717 hist56 := by decide +kernel
theorem arithmetic64 : Arithmetic 6 4 47700965678 hist64 := by decide +kernel
theorem arithmetic65 : Arithmetic 6 5 201299925768204 hist65 := by decide +kernel
theorem arithmetic73 : Arithmetic 7 3 726845096 hist73 := by decide +kernel
theorem arithmetic74 : Arithmetic 7 4 1572649427310935 hist74 := by decide +kernel
theorem arithmetic82 : Arithmetic 8 2 2946 hist82 := by decide +kernel
theorem arithmetic83 : Arithmetic 8 3 367056866319 hist83 := by decide +kernel
theorem arithmetic91 : Arithmetic 9 1 14 hist91 := by decide +kernel
theorem arithmetic92 : Arithmetic 9 2 7274 hist92 := by decide +kernel

structure RanksCorrect : Prop where
  h46 : Frequencies 4 6 hist46
  h47 : Frequencies 4 7 hist47
  h55 : Frequencies 5 5 hist55
  h56 : Frequencies 5 6 hist56
  h64 : Frequencies 6 4 hist64
  h65 : Frequencies 6 5 hist65
  h73 : Frequencies 7 3 hist73
  h74 : Frequencies 7 4 hist74
  h82 : Frequencies 8 2 hist82
  h83 : Frequencies 8 3 hist83
  h92 : Frequencies 9 2 hist92

theorem entry47 (h : RanksCorrect) : profileCount [4,7] = 604 := by
  have hu := count_from_distribution arithmetic47 h.h47
  have hl := count_from_distribution arithmetic46 h.h46
  rw [difference_formula (k := 6) (d := 4) (by decide), hu, hl]

theorem entry56 (h : RanksCorrect) : profileCount [5,6] = 6134852553 := by
  have hu := count_from_distribution arithmetic56 h.h56
  have hl := count_from_distribution arithmetic55 h.h55
  rw [difference_formula (k := 5) (d := 5) (by decide), hu, hl]

theorem entry65 (h : RanksCorrect) : profileCount [6,5] = 201252224802526 := by
  have hu := count_from_distribution arithmetic65 h.h65
  have hl := count_from_distribution arithmetic64 h.h64
  rw [difference_formula (k := 4) (d := 6) (by decide), hu, hl]

theorem entry74 (h : RanksCorrect) : profileCount [7,4] = 1572648700465839 := by
  have hu := count_from_distribution arithmetic74 h.h74
  have hl := count_from_distribution arithmetic73 h.h73
  rw [difference_formula (k := 3) (d := 7) (by decide), hu, hl]

theorem entry83 (h : RanksCorrect) : profileCount [8,3] = 367056863373 := by
  have hu := count_from_distribution arithmetic83 h.h83
  have hl := count_from_distribution arithmetic82 h.h82
  rw [difference_formula (k := 2) (d := 8) (by decide), hu, hl]

theorem entry92 (h9 : Nat.card (ScalarTypes 9) = 14) (h : RanksCorrect) : profileCount [9,2] = 7260 := by
  have hu := count_from_distribution arithmetic92 h.h92
  have hl := (all_one_eq_scalar 9).trans h9
  rw [difference_formula (k := 1) (d := 9) (by decide), hu, hl]

theorem table_two_of_ranks (h9 : Nat.card (ScalarTypes 9) = 14) (h : RanksCorrect) :
    Matches 2 rows2 := by
  apply (matches_iff_remaining check2 (by decide)).mpr
  have he : remaining 2 = [[4,7],[5,6],[6,5],[7,4],[8,3],[9,2],[10,1]] := by decide +kernel
  intro p hp
  rw [he] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact entry47 h
  · exact entry56 h
  · exact entry65 h
  · exact entry74 h
  · exact entry83 h
  · exact entry92 h9 h
  · exact profile_ten_one

end Gruppen2048.Binary
