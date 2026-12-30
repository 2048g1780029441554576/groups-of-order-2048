module

public import Gruppen2048.LayerEval

/-! Einzelne echte Identitätsklasse des ersten Rahmens von 5222.
Geprüft wird hier die Auswertung der gelieferten Koeffizienten. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Eval

def pilot : Code := ⟨20,4,0,[0,0,0,0,0,0],[[0,0,0,1024,1],[1024,1,0,0]]⟩

theorem pilot_ok : valid pilot = true ∧ value pilot = 1835008 := by decide +kernel

#print axioms pilot_ok

end Gruppen2048.Binary.Fourth.Layer.Eval
