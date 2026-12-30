module

public import Gruppen2048.Tables

/-!
Der exakte Zahlenwert folgt unter neun ausdrücklich ausgewiesenen
Voraussetzungen. Keine dieser neun Voraussetzungen ist hier ein Axiom.
-/
@[expose] public section

namespace Gruppen2048

theorem subtotal_45 : (rows4.map Prod.snd).sum + (rows5.map Prod.snd).sum = 969888405 := by
  rw [check4.2.2, check5.2.2]

theorem classes_45 (h4 : Matches 4 rows4) (h5 : Matches 5 rows5) :
    classCount 4 = 963115171 ∧ classCount 5 = 6773234 :=
  ⟨class_from_table (by decide) check4 h4, class_from_table (by decide) check5 h5⟩

/-- Diese rein numerische Rechnung benutzt nur die hier festgehaltenen Daten. -/
theorem sum_of_tables :
    1 + (rows2.map Prod.snd).sum + (rows3.map Prod.snd).sum +
    (rows4.map Prod.snd).sum + (rows5.map Prod.snd).sum +
    (rows6.map Prod.snd).sum + (rows7.map Prod.snd).sum +
    (rows8.map Prod.snd).sum + (rows9.map Prod.snd).sum +
    (rows10.map Prod.snd).sum + 1 = 1780029441554576 := by
  rw [check2.2.2, check3.2.2, check4.2.2, check5.2.2, check6.2.2, check7.2.2,
    check8.2.2, check9.2.2, check10.2.2]

/-- Bedingte Folgerung für die Zahl aller Isomorphietypen der Ordnung 2048. -/
theorem total_if_tables_correct
    (h2 : Matches 2 rows2) (h3 : Matches 3 rows3) (h4 : Matches 4 rows4)
    (h5 : Matches 5 rows5) (h6 : Matches 6 rows6) (h7 : Matches 7 rows7)
    (h8 : Matches 8 rows8) (h9 : Matches 9 rows9) (h10 : Matches 10 rows10) :
    numberOfGroups 2048 = 1780029441554576 := by
  rw [partition_classes]
  simp only [classes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, count_one,
    class_from_table (by decide) check2 h2, class_from_table (by decide) check3 h3,
    class_from_table (by decide) check4 h4, class_from_table (by decide) check5 h5,
    class_from_table (by decide) check6 h6, class_from_table (by decide) check7 h7,
    class_from_table (by decide) check8 h8, class_from_table (by decide) check9 h9,
    class_from_table (by decide) check10 h10, count_eleven]
  decide

end Gruppen2048
