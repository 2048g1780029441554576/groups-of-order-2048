module

public import Gruppen2048.Final

/-! # Die Anzahl der Gruppen der Ordnung 2048 -/

public section

namespace Gruppen2048

/-- Es gibt bis auf Isomorphie genau 1.780.029.441.554.576 Gruppen der Ordnung 2048. -/
theorem groups_2048 : numberOfGroups 2048 = 1780029441554576 :=
  groups_2048_of_none (by decide +kernel)

#print axioms groups_2048

end Gruppen2048
