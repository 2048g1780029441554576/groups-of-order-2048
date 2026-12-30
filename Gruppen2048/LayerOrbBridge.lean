module

public import Gruppen2048.LayerOrbGroups
public import Gruppen2048.LayerBlock0

/-! Die 33 Zeilen aus LayerBlock0 gelten direkt für g. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Pilot5222

theorem orbBlockZero (j : Jobs F0.i0) : Row a o g F0.i0 j := F0.block_zero j

theorem orbRemaining (codes : ∀ i : I, i ≠ F0.i0 → ∀ j : Jobs i,
    (o i).Explains (orbRep i j) ((block i).entries.get j).code) :
    profileCount [5,2,2,2] = 171709 := by
  apply orbWithGroups
  intro i
  by_cases hi : i = F0.i0
  · subst i
    exact orbBlockZero
  · exact codes i hi

#print axioms orbBlockZero
#print axioms orbRemaining

end Gruppen2048.Binary.Fourth.Layer.Pilot5222
