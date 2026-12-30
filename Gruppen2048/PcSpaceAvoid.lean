module

public import Gruppen2048.PcSpaceBad
public import Gruppen2048.PcSpaceRange
public import Gruppen2048.PcSpaceFixed

/-! Die Bilder der Spalten sind bereits modulo dem verbotenen Raum unabhängig. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {A : Type} [Group A] {d k : ℕ}

def Avoids (K : Plane d) (f : Columns d k) : Prop :=
  ∀ x : Vec k, f x ∈ K → x = 0

abbrev FreeColumns (K : Plane d) (k : ℕ) := {f : Columns d k // Avoids K f}

def freePredicate (K : Plane d) (k : ℕ) (U : Plane d) : Prop :=
  rankOf U = k ∧ Disjoint K U

@[instance_reducible] def freeAction (ρ : A →* BasisChange d) {K : Plane d}
    (hp : Preserves ρ K) (k : ℕ) : MulAction (A × BasisChange k) (FreeColumns K k) where
  smul g f := ⟨(ρ g.1).toLinearMap.comp (f.val.comp g.2.symm.toLinearMap), by
    intro x hx
    have h := f.property (g.2.symm x) ((hp g.1 _).mpr hx)
    exact g.2.symm.injective (h.trans (map_zero g.2.symm).symm)⟩
  one_smul f := by
    apply Subtype.ext
    letI := columnsAction ρ k
    exact one_smul (A × BasisChange k) f.val
  mul_smul g h f := by
    apply Subtype.ext
    letI := columnsAction ρ k
    exact mul_smul g h f.val

noncomputable def freeOrbits (ρ : A →* BasisChange d) {K : Plane d}
    (hp : Preserves ρ K) (k : ℕ) : ℕ :=
  letI := freeAction ρ hp k
  Nat.card (Quotient (MulAction.orbitRel (A × BasisChange k) (FreeColumns K k)))

noncomputable def freeTerm (K : Plane d) (g : BasisChange d) (b : BasisChange k) :=
  Nat.card {f : Columns d k // Avoids K f ∧ f ∈ (difference g b).ker}

end Gruppen2048.Binary.Space
