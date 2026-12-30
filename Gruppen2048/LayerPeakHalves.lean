module

public import Gruppen2048.LayerJoint

/-! Große gemeinsame Rangproben teilen, ohne für jede Spalte eine neue
Kernelrechnung beginnen zu müssen. -/
@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Peak

theorem halves (a b : ℕ) {p : Fin (a+b) → Prop}
    (hl : ∀ i : Fin a, p (Fin.castAdd b i)) (hr : ∀ i : Fin b, p (Fin.natAdd a i)) :
    ∀ i, p i := by
  intro i
  induction i using Fin.addCases with
  | left j => exact hl j
  | right j => exact hr j

#print axioms halves

end Gruppen2048.Binary.Fourth.Layer.Peak
