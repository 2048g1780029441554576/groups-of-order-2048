module

public import Gruppen2048.Monomials

/-! # Stellen der quadratischen Formen in drei Variablen -/

@[expose] public section

namespace Gruppen2048.Binary

def places3 : Places := [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]

theorem places_good3 : GoodPlaces 3 6 places3 := by decide +kernel

end Gruppen2048.Binary
