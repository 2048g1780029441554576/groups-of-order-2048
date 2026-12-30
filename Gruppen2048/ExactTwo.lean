module

public import Gruppen2048.MatrixBridge
public import Gruppen2048.KernBounds
public import Gruppen2048.KernTest
public import Gruppen2048.CentralTest
public import Gruppen2048.ProbeTree1
public import Gruppen2048.ProbeTree2
public import Gruppen2048.ProbeTree3
public import Gruppen2048.ProbeTree4
public import Gruppen2048.ProbeTree5
public import Gruppen2048.ProbeTree6
public import Gruppen2048.ProbeTree7
public import Gruppen2048.ProbeTree8
public import Gruppen2048.ProbeTree9
public import Gruppen2048.Substitution4
public import Gruppen2048.Substitution5
public import Gruppen2048.Substitution6
public import Gruppen2048.Substitution7
public import Gruppen2048.Substitution8
public import Gruppen2048.Substitution9
public import Gruppen2048.Tables
public import Gruppen2048.Feasible
public import Gruppen2048.OneDimensional

/-!
# Die vollständige Zählung in Exponent-2-Klasse zwei

Die Tabellen werden als konkrete Zahlenlisten eingelesen. In jeder Dimension
sind alle Invertierbarkeits-, Trennungs-, Stabilisator- und Rangprüfungen
Bestandteil der Beweise. Es gibt keine Annahme über die Erzeugerprogramme.
-/

@[expose] public section

namespace Gruppen2048.Binary

theorem reps1 : ClassList (representatives 1 matrices1 weights1) :=
  checked1 centralBounds1

theorem reps2 : ClassList (representatives 2 matrices2 weights2) :=
  checked2 centralBounds2

theorem reps3 : ClassList (representatives 3 matrices3 weights3) :=
  checked3 centralBounds3

theorem reps4 : ClassList (representatives 4 matrices4 weights4) :=
  checked4 centralBounds4

theorem reps5 : ClassList (representatives 5 matrices5 weights5) :=
  checked5 centralBounds5

theorem reps6 : ClassList (representatives 6 matrices6 weights6) :=
  checked6 centralBounds6

theorem reps7 : ClassList (representatives 7 matrices7 weights7) :=
  checked7 centralBounds7

theorem reps8 : ClassList (representatives 8 matrices8 weights8) :=
  checked8 centralBounds8

theorem reps9 : ClassList (representatives 9 matrices9 weights9) :=
  checked9 centralBounds9

theorem orbits46 : Nat.card (AllTypes 4 6) = 14506 :=
  count_from_matrix
    (realize_matrices same_length4 same_length6 reps4 reps6
      matrices_good4 matrices_good6 places_good4 subst4 spread46
      sub_bound4 shifts_bound46 kernel_rows46)
    totalMatrix46

theorem orbits47 : Nat.card (AllTypes 4 7) = 15110 :=
  count_from_matrix
    (realize_matrices same_length4 same_length7 reps4 reps7
      matrices_good4 matrices_good7 places_good4 subst4 spread47
      sub_bound4 shifts_bound47 kernel_rows47)
    totalMatrix47

theorem exact_4_7 : profileCount [4,7] = 604 := by
  rw [difference_formula (d := 4) (k := 6) (by decide), orbits47, orbits46]

theorem orbits55 : Nat.card (AllTypes 5 5) = 384484164 :=
  count_from_matrix
    (realize_matrices same_length5 same_length5 reps5 reps5
      matrices_good5 matrices_good5 places_good5 subst5 spread55
      sub_bound5 shifts_bound55 kernel_rows55)
    totalMatrix55

theorem orbits56 : Nat.card (AllTypes 5 6) = 6519336717 :=
  count_from_matrix
    (realize_matrices same_length5 same_length6 reps5 reps6
      matrices_good5 matrices_good6 places_good5 subst5 spread56
      sub_bound5 shifts_bound56 kernel_rows56)
    totalMatrix56

theorem exact_5_6 : profileCount [5,6] = 6134852553 := by
  rw [difference_formula (d := 5) (k := 5) (by decide), orbits56, orbits55]

theorem orbits64 : Nat.card (AllTypes 6 4) = 47700965678 :=
  count_from_matrix
    (realize_matrices same_length6 same_length4 reps6 reps4
      matrices_good6 matrices_good4 places_good6 subst6 spread64
      sub_bound6 shifts_bound64 kernel_rows64)
    totalMatrix64

theorem orbits65 : Nat.card (AllTypes 6 5) = 201299925768204 :=
  count_from_matrix
    (realize_matrices same_length6 same_length5 reps6 reps5
      matrices_good6 matrices_good5 places_good6 subst6 spread65
      sub_bound6 shifts_bound65 kernel_rows65)
    totalMatrix65

theorem exact_6_5 : profileCount [6,5] = 201252224802526 := by
  rw [difference_formula (d := 6) (k := 4) (by decide), orbits65, orbits64]

theorem orbits73 : Nat.card (AllTypes 7 3) = 726845096 :=
  count_from_matrix
    (realize_matrices same_length7 same_length3 reps7 reps3
      matrices_good7 matrices_good3 places_good7 subst7 spread73
      sub_bound7 shifts_bound73 kernel_rows73)
    totalMatrix73

theorem orbits74 : Nat.card (AllTypes 7 4) = 1572649427310935 :=
  count_from_matrix
    (realize_matrices same_length7 same_length4 reps7 reps4
      matrices_good7 matrices_good4 places_good7 subst7 spread74
      sub_bound7 shifts_bound74 kernel_rows74)
    totalMatrix74

theorem exact_7_4 : profileCount [7,4] = 1572648700465839 := by
  rw [difference_formula (d := 7) (k := 3) (by decide), orbits74, orbits73]

theorem orbits82 : Nat.card (AllTypes 8 2) = 2946 :=
  count_from_matrix
    (realize_matrices same_length8 same_length2 reps8 reps2
      matrices_good8 matrices_good2 places_good8 subst8 spread82
      sub_bound8 shifts_bound82 kernel_rows82)
    totalMatrix82

theorem orbits83 : Nat.card (AllTypes 8 3) = 367056866319 :=
  count_from_matrix
    (realize_matrices same_length8 same_length3 reps8 reps3
      matrices_good8 matrices_good3 places_good8 subst8 spread83
      sub_bound8 shifts_bound83 kernel_rows83)
    totalMatrix83

theorem exact_8_3 : profileCount [8,3] = 367056863373 := by
  rw [difference_formula (d := 8) (k := 2) (by decide), orbits83, orbits82]

theorem orbits91 : Nat.card (AllTypes 9 1) = 14 :=
  count_from_matrix
    (realize_matrices same_length9 same_length1 reps9 reps1
      matrices_good9 matrices_good1 places_good9 subst9 spread91
      sub_bound9 shifts_bound91 kernel_rows91)
    totalMatrix91

theorem orbits92 : Nat.card (AllTypes 9 2) = 7274 :=
  count_from_matrix
    (realize_matrices same_length9 same_length2 reps9 reps2
      matrices_good9 matrices_good2 places_good9 subst9 spread92
      sub_bound9 shifts_bound92 kernel_rows92)
    totalMatrix92

theorem exact_9_2 : profileCount [9,2] = 7260 := by
  rw [difference_formula (d := 9) (k := 1) (by decide), orbits92, orbits91]

end Gruppen2048.Binary

namespace Gruppen2048

open Binary

theorem matches_two : Matches 2 rows2 := by
  apply (matches_iff_remaining check2 (by decide)).mpr
  have he : remaining 2 = [[4,7],[5,6],[6,5],[7,4],[8,3],[9,2],[10,1]] := by decide +kernel
  intro p hp
  rw [he] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exact_4_7
  · exact exact_5_6
  · exact exact_6_5
  · exact exact_7_4
  · exact exact_8_3
  · exact exact_9_2
  · exact profile_ten_one

theorem count_two : classCount 2 = 1774274116992170 :=
  class_from_table (by decide) check2 matches_two

end Gruppen2048
