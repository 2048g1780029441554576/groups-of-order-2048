module

public import Gruppen2048.Forms
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace Gruppen2048.Binary

def polar {U : Type} [Add U] (q : U → F) (x y : U) : F := q (x+y) - q x - q y

def IsQuad {U : Type} [Add U] [Zero U] (q : U → F) : Prop :=
  q 0 = 0 ∧ ∀ x y z, polar q (x+y) z = polar q x z + polar q y z

abbrev Scalar (d : ℕ) := {q : Vec d → F // IsQuad q}

def scalarRel (d : ℕ) : Setoid (Scalar d) where
  r q r := ∃ b : Vec d ≃ₗ[F] Vec d, ∀ x, q.val x = r.val (b x)
  iseqv := {
    refl := fun _ => ⟨LinearEquiv.refl _ _, fun _ => rfl⟩
    symm := by
      rintro q r ⟨b,h⟩
      exact ⟨b.symm, fun x => by rw [h, b.apply_symm_apply]⟩
    trans := by
      rintro q r s ⟨b,h⟩ ⟨c,j⟩
      exact ⟨b.trans c, fun x => (h x).trans (j _)⟩
  }

abbrev ScalarTypes (d : ℕ) := Quotient (scalarRel d)
def scalarClass {d : ℕ} (q : Scalar d) : ScalarTypes d := Quotient.mk _ q

theorem scalarClass_eq {d : ℕ} (q r : Scalar d) :
    scalarClass q = scalarClass r ↔ ∃ b : Vec d ≃ₗ[F] Vec d, ∀ x, q.val x = r.val (b x) :=
  Quotient.eq

end Gruppen2048.Binary
