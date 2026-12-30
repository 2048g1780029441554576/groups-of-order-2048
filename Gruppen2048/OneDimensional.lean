module

public import Gruppen2048.ScalarBridge
public import Gruppen2048.ScalarLower
public import Gruppen2048.ScalarUpper

/-!
Der Eintrag [10,1] der Klasse 2 folgt aus einer Klassifikation der
skalaren quadratischen Formen. Für dieses Ergebnis ist kein externer
Rechenwert erforderlich.
-/

@[expose] public section

namespace Gruppen2048.Binary

theorem scalar_ten : Nat.card (ScalarTypes 10) = 16 := le_antisymm scalar_upper scalar_lower

theorem profile_ten_one : profileCount [10,1] = 15 := by
  rw [class_two_formula (by decide) (by decide), scalar_count, scalar_ten]

end Gruppen2048.Binary
