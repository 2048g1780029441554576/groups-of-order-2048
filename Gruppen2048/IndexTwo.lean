module

public import Gruppen2048.Boundary
public import Gruppen2048.Parent

/-! Die fünf Normalformen mit zyklischer Untergruppe vom Index zwei. -/

@[expose] public section

namespace Gruppen2048

def normalPairs : List (ℕ × ℕ) := [(1,0),(513,0),(511,0),(1023,0),(1023,512)]

def HasPair (G : Type) [Group G] (p : ℕ × ℕ) : Prop :=
  ∃ x y : G, orderOf x = 1024 ∧ y ∉ Subgroup.zpowers x ∧
    y * x * y⁻¹ = x ^ p.1 ∧ y ^ 2 = x ^ p.2

end Gruppen2048
