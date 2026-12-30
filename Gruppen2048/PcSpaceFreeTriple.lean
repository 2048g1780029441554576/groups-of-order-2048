module

public import Gruppen2048.PcSpaceFreeTwo
public import Gruppen2048.PcSpaceJointProbe

/-! Die sieben nichtleeren Summen müssen den verbotenen Unterraum meiden. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

def FreeTriple {d : ℕ} (K : Plane d) (x y z : Vec d) : Prop :=
  (x ∉ K ∧ y ∉ K ∧ x + y ∉ K) ∧
  (z ∉ K ∧ x + z ∉ K ∧ y + z ∉ K ∧ x + y + z ∉ K)

end Gruppen2048.Binary.Space
