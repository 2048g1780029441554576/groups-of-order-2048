module

public import Gruppen2048.ClassTwo

/-!
Quadratische Abbildungen ohne Erzeugungsbedingung. Die Basiswechsel in
Quelle und Ziel wirken auf der gesamten Menge, auch bei kleinerem Bildrang.
-/

@[expose] public section

namespace Gruppen2048.Binary

def QuadLaw {d k : ℕ} (q : Vec d → Vec k) : Prop :=
  q 0 = 0 ∧ ∀ x y z, q (x+y+z) - q (x+y) - q z =
    (q (x+z) - q x - q z) + (q (y+z) - q y - q z)

abbrev AllMaps (d k : ℕ) := {q : Vec d → Vec k // QuadLaw q}

def allRel (d k : ℕ) : Setoid (AllMaps d k) where
  r q r := ∃ (a : BasisChange k) (b : BasisChange d), ∀ x, a (q.val x) = r.val (b x)
  iseqv := {
    refl := fun _ => ⟨LinearEquiv.refl _ _, LinearEquiv.refl _ _, fun _ => rfl⟩
    symm := by
      rintro q r ⟨a,b,h⟩
      refine ⟨a.symm, b.symm, fun x => ?_⟩
      rw [← a.injective.eq_iff, a.apply_symm_apply, h, b.apply_symm_apply]
    trans := by
      rintro q r s ⟨a,b,h⟩ ⟨c,e,j⟩
      exact ⟨a.trans c, b.trans e, fun x => (congrArg c (h x)).trans (j _)⟩
  }

abbrev AllTypes (d k : ℕ) := Quotient (allRel d k)
def allClass {d k : ℕ} (q : AllMaps d k) : AllTypes d k := Quotient.mk _ q

theorem allClass_eq {d k : ℕ} (q r : AllMaps d k) :
    allClass q = allClass r ↔
      ∃ (a : BasisChange k) (b : BasisChange d), ∀ x, a (q.val x) = r.val (b x) :=
  Quotient.eq

end Gruppen2048.Binary
