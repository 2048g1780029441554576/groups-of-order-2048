module

public import Gruppen2048.QuarticFlatJointInput

/-! Separating the sum into stable flags, actions on the radical, marks and quadratic rows. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

variable {d e r k : ℕ} {g : BasisChange d} {X : Floor d r} {Q : Rows d k}
    {M : Marks d k} {H : BasisChange r} {K : BasisChange k} {S : Vec r →ₗ[F] Vec k}
    {q : Coeffs r}

open Incidence

scoped instance finiteRows : Finite (Rows d k) := Module.finite_of_finite F
scoped instance finiteMarks : Finite (Marks d k) := Module.finite_of_finite F
scoped instance finiteFloor : Finite (Floor d r) :=
  Finite.of_injective (fun t : Floor d r => (t.val : Set (Coeffs d)))
    (fun _ _ h => Subtype.ext (SetLike.coe_injective h))
scoped instance finiteChange : Finite (BasisChange k) := finite_basis k

abbrev Flags (g : BasisChange d) (r : ℕ) :=
  {u : Covec d × Floor d r // u.1 ≠ 0 ∧ (∀ x, u.1 (g x) = u.1 x) ∧
    u.2.val ≤ LinearMap.range (Pairing.pureLinear u.1) ∧ FloorStable g u.2}

abbrev Valid (g : BasisChange d) (C : Covec d) (X : Floor d r) (K : BasisChange k) (M : Marks d k) :=
  {Q : Rows d k // Free X Q ∧ Congruent g X Q K ∧ partialLaw C (expand (markArray M Q))}

abbrev Labels (g : BasisChange d) (C : Covec d) (K : BasisChange k) :=
  {M : Marks d k // MarkMove g C M K}

def input_equiv (g : BasisChange d) (r k : ℕ) :
    Input g r k ≃ Σ f : Flags g r, Σ K : BasisChange k, Σ m : Labels g f.val.1 K,
      Valid g f.val.1 f.val.2 K m.val where
  toFun i := ⟨⟨(i.C,i.X),i.nz,i.char,i.below,i.invariant⟩,i.K,⟨i.M,i.marked⟩,i.Q,i.free,i.rows,i.law⟩
  invFun u := ⟨u.1.val.1,u.1.property.1,u.1.property.2.1,u.1.val.2,u.1.property.2.2.1,
    u.1.property.2.2.2,u.2.1,u.2.2.1.val,u.2.2.1.property,u.2.2.2.val,u.2.2.2.property.1,
    u.2.2.2.property.2.1,u.2.2.2.property.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def contribution (g : BasisChange d) (C : Covec d) (X : Floor d r)
    (K : BasisChange k) (M : Marks d k) :=
  tally (fun Q : Valid g C X K M => Nat.card (LiftRows g X M Q.val) * weight g C M Q.val)

noncomputable def labels (g : BasisChange d) (C : Covec d) (X : Floor d r) (K : BasisChange k) :=
  tally (fun m : Labels g C K => contribution g C X K m.val)

noncomputable def symp (f : Flags g r) :=
  Nat.card (Symplectic (axis_exists.mp f.property.2.2.2).choose)

noncomputable def flagWeight (k : ℕ) (f : Flags g r) :=
  symp f * tally (fun K : BasisChange k => labels g f.val.1 f.val.2 K)

theorem mass_flags (g : BasisChange d) (hr : 0 < r) (he : e = r + k) :
    mass g hr he = tally (flagWeight (g := g) (r := r) k) := by
  rw [mass_input]
  let E := input_equiv g r k
  rw [tally_equiv E Input.value (fun z => (E.symm z).value) (fun i => by rw [E.symm_apply_apply])]
  rw [tally_sigma]
  apply tally_congr
  intro f
  rw [flagWeight,← mul_tally,tally_sigma]
  apply tally_congr
  intro K
  rw [labels,← mul_tally,tally_sigma]
  apply tally_congr
  intro M
  rw [contribution,← mul_tally]
  apply tally_congr
  intro Q
  rw [Input.value,mul_assoc]
  rfl

set_option Elab.async false in
#print axioms mass_flags

end Gruppen2048.Binary.Fourth.Flat.Joint
