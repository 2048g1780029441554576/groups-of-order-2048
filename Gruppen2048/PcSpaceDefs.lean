module

public import Gruppen2048.Burnside
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Projection

/-!
# Bahnen von Unterräumen unter einer linearen Wirkung

Der Rang eines Bildes ist invariant unter dem Wechsel der Basis des
Definitionsraums. Für die Zählung dürfen daher zunächst alle linearen
Abbildungen einschließlich derer mit kleinerem Rang betrachtet werden.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {A : Type} [Group A] {d k : ℕ}

abbrev Plane (d : ℕ) := Submodule F (Vec d)
abbrev Columns (d k : ℕ) := Vec k →ₗ[F] Vec d
noncomputable abbrev rankOf {d : ℕ} (U : Plane d) : ℕ := Module.finrank F U

def imageRel (ρ : A →* BasisChange d) (P : Plane d → Prop) : Setoid {U : Plane d // P U} where
  r U W := ∃ a : A, ∀ v, v ∈ U.val ↔ ρ a v ∈ W.val
  iseqv := {
    refl := fun U => ⟨1, fun v => by rw [map_one]; rfl⟩
    symm := by
      rintro U W ⟨a,ha⟩
      refine ⟨a⁻¹,fun v => ?_⟩
      have h := (ha (ρ a⁻¹ v)).symm
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel,map_one] at h
      exact h
    trans := by
      rintro U W Y ⟨a,ha⟩ ⟨b,hb⟩
      refine ⟨b*a,fun v => ?_⟩
      rw [map_mul]
      exact (ha v).trans (hb _)
  }

abbrev Spaces (ρ : A →* BasisChange d) (P : Plane d → Prop) := Quotient (imageRel ρ P)

noncomputable def number (ρ : A →* BasisChange d) (P : Plane d → Prop) : ℕ :=
  Nat.card (Spaces ρ P)

@[instance_reducible] def columnsAction (ρ : A →* BasisChange d) (k : ℕ) :
    MulAction (A × BasisChange k) (Columns d k) where
  smul g f := (ρ g.1).toLinearMap.comp (f.comp g.2.symm.toLinearMap)
  one_smul f := by
    change (ρ 1).toLinearMap.comp (f.comp (1 : BasisChange k).symm.toLinearMap) = f
    rw [map_one]
    rfl
  mul_smul g h f := by
    change (ρ (g.1*h.1)).toLinearMap.comp (f.comp (g.2*h.2).symm.toLinearMap) = _
    rw [map_mul]
    rfl

noncomputable def allOrbits (ρ : A →* BasisChange d) (k : ℕ) : ℕ :=
  letI := columnsAction ρ k
  Nat.card (Quotient (MulAction.orbitRel (A × BasisChange k) (Columns d k)))

end Gruppen2048.Binary.Space
