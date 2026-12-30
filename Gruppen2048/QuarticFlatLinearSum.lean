module

public import Gruppen2048.QuarticFlatModels
public import Gruppen2048.QuarticFlatReduction

/-! Reduction of the remaining incidence identity to finite linear data in dimension six. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat

open Third Third.Pairing

noncomputable def Code.linearMass {d : ℕ} (g : BasisChange d) : ℕ :=
  let := Fintype.ofFinite (Code.Models g)
  ∑ z : Code.Models g, Code.modelWeight z

theorem Code.linearMass_eq {d : ℕ} (g : BasisChange d) :
    Code.points 3 g = Code.linearMass g := by
  let := Fintype.ofFinite (Code.Models g)
  exact Code.points_models g

def Incidence.Linear6 : Prop :=
  ∀ (P : BasisChange 6) g, g ∈ matrices6 → DualColumns P g →
    Code.linearMass P = Incidence.mass 6 21 places6 g

theorem Incidence.linear_iff : Incidence.Linear6 ↔ Incidence.Correct6 := by
  simp only [Incidence.Linear6,Incidence.Correct6,Code.linearMass_eq]

theorem target_of_linear (h : Incidence.Linear6) : Nat.card (Target 6 3) = 248484 :=
  target_of_incidence (Incidence.linear_iff.mp h)

theorem profile_of_linear (h : Incidence.Linear6)
    (cyclic : Nat.card (Chain.FallTypes 0 6 2) = 308402729) :
    profileCount [6,3,1,1] = 308651213 := profile_of_incidence (Incidence.linear_iff.mp h) cyclic

end Gruppen2048.Binary.Fourth.Flat
