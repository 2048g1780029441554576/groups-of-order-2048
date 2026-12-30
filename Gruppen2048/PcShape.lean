module

public import Gruppen2048.Parent

/-! Größen der ganzen Reihenglieder als von der Gruppenordnung unabhängige Profilbedingung. -/

@[expose] public section

namespace Gruppen2048.PC

def HasShape (G : Type) [Group G] (p : List ℕ) : Prop :=
  ∀ i : ℕ, Nat.card (series G i) = 2 ^ (p.drop i).sum

end Gruppen2048.PC
