module

public import Gruppen2048.CubicNormalize
public import Gruppen2048.CubicDefect
public import Gruppen2048.CubicFactor

/-! Die Hebbarkeit eines zweistufigen Quotienten ist durch eine einzige
Gleichung in den beiden Variablen x und y charakterisiert. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {M : Type} [AddCommGroup M] {d e h : ℕ}

def Compatible (s : Family d e) (S : Vec e →ₗ[F] Vec h) (B : ActionData d e h) : Prop :=
  ∀ x y, S (cross s x y + cross s y x) +
    (B x (cross s x y + cross s y x) + B y (quad s x)) = 0

def Full (S : Vec e →ₗ[F] Vec h) (B : ActionData d e h) : Prop :=
  AddSubgroup.closure (Set.range S ∪ {z | ∃ x w, B x w = z}) = ⊤

theorem compatible_iff (s : Family d e) (S : Vec e →ₗ[F] Vec h) (B : ActionData d e h) :
    Compatible s S B ↔ Boundary (defect s S B) := by
  rw [boundary_iff_obstruction (defect_tri s S B)]
  simp only [Compatible,defect_obstruction]

namespace Layers

variable {L : Layers M e h} {s : Family d e} {B : ActionData d e h}

theorem compatible_of_cocycle {t : Vec d → Vec d → M} (h : L.Cocycle B t)
    (ht : ∀ x y, L.proj (t x y) = cross s x y) : Compatible s L.square B := by
  obtain ⟨v,hv⟩ := L.above_exists s
  obtain ⟨c,rfl⟩ := L.factor_exists hv t ht
  exact (compatible_iff _ _ _).mpr ⟨c,(hv.cocycle_iff B c).mp h⟩

theorem compatible_iff_lift (L : Layers M e h) (s : Family d e) (B : ActionData d e h) :
    Compatible s L.square B ↔ ∃ t, L.Cocycle B t ∧
      (∀ x y, L.proj (t x y) = cross s x y) ∧ (∀ x, t 0 x = 0) ∧ (∀ x, t x 0 = 0) := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := L.above_exists s
    obtain ⟨c,hc,hl,hr⟩ := normalized_boundary (defect_tri s L.square B) ((compatible_iff _ _ _).mp h)
    refine ⟨_,(hv.cocycle_iff B c).mpr hc,hv.proj_factor c,?_,?_⟩
    · intro x
      simp [factor,sectionLift,hl,bitLift_zero]
    · intro x
      simp [factor,sectionLift,hr,bitLift_zero]
  · rintro ⟨t,hc,ht,_,_⟩
    exact compatible_of_cocycle hc ht

end Layers

end Gruppen2048.Binary.Third
