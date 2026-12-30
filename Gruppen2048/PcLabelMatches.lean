module

public import Gruppen2048.PcBasisJoin
public import Gruppen2048.PcGrowPiece

/-! Eine Realisierung ist zugleich Zeuge für die Zuordnung einer
Basis zu einem konkreten Kindcode. -/

@[expose] public section

namespace Gruppen2048.PC

def LabelMatches (p : List ℕ) (k : ℕ) (a : BasisLabel) (s : Code) :=
  ∃ (G : Type) (_ : Group G), HasShape G (p ++ [k]) ∧ HasBasis p k G a ∧ HasCode G s

end Gruppen2048.PC
