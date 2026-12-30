module

public import Gruppen2048.QuarticFlatJointBlocks

/-! An invariant alternating polarization admits an invariant quadratic refinement. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

variable {d e r k : ℕ} {g : BasisChange d} {X : Floor d r} {Q : Rows d k}
    {M : Marks d k} {H : BasisChange r} {K : BasisChange k} {S : Vec r →ₗ[F] Vec k}
    {q : Coeffs r}

def Preserves (H : BasisChange r) (D : Vec r →ₗ[F] Covec r) :=
  ∀ x y, D (H x) (H y) = D x y

abbrev Symplectic (H : BasisChange r) :=
  {D : Vec r →ₗ[F] Covec r // Function.Injective D ∧ Preserves H D ∧
    ∃ q, Base.Many.polar q = D}

theorem FormMove.preserves (h : FormMove M q H S) : Preserves H (Base.Many.polar q) := by
  intro x y
  have hh := h (x+y)
  rw [map_add,Base.Many.diag_add,map_add,map_add,Prod.snd_add,Base.Many.diag_add] at hh
  linear_combination hh - h x - h y

theorem difference_linear {q q' : Coeffs r} (h : Base.Many.polar q = Base.Many.polar q') :
    ∃ l : Covec r, ∀ x, Scalar.value q x = Scalar.value q' x + l x := by
  let l := lineAdditive (fun x => Scalar.value q x - Scalar.value q' x) (by
    intro x y
    rw [Base.Many.diag_add,Base.Many.diag_add,h]
    abel)
  exact ⟨l,fun x => (add_sub_cancel _ _).symm⟩

theorem with_linear (q : Coeffs r) (l : Covec r) :
    ∃ q', Base.Many.polar q' = Base.Many.polar q ∧
      ∀ x, Scalar.value q' x = Scalar.value q x + l x := by
  let f := fun x y => Scalar.form q x y + l x * l y
  have hf : Normal f := normal_bil
    (fun x y z => by simp only [f,Scalar.left,map_add,add_mul]; abel)
    (fun x y z => by simp only [f,Scalar.right,map_add,mul_add]; abel)
  obtain ⟨q',hq'⟩ := Scalar.represent hf
  have he (x) : Scalar.value q' x = Scalar.value q x + l x := by
    rw [← hq']; dsimp only [f]; rw [Base.Single.scalar_square]; rfl
  refine ⟨q',LinearMap.ext fun x => LinearMap.ext fun y => ?_,he⟩
  have hh := he (x+y)
  rw [Base.Many.diag_add,Base.Many.diag_add,he,he,map_add] at hh
  linear_combination hh

theorem invariant (D : Symplectic H) :
    ∃ q, Base.Many.polar q = D.val ∧ ∀ x, Scalar.value q (H x) = Scalar.value q x := by
  obtain ⟨u,hu⟩ := D.property.2.2
  let l := lineAdditive (fun x => Scalar.value u (H x) - Scalar.value u x) (by
    intro x y
    rw [map_add,Base.Many.diag_add,Base.Many.diag_add,hu,D.property.2.1]
    abel)
  let L := H.toLinearMap - LinearMap.id
  obtain ⟨J,hJ⟩ := dual_pseudoinverse L
  obtain ⟨q,hq,he⟩ := with_linear u (l.comp J)
  refine ⟨q,hq.trans hu,fun x => ?_⟩
  have hh : l (J (L x) - x) = 0 := by
    have hz : L (J (L x) - x) = 0 := by rw [map_sub,hJ,sub_self]
    have hi : H (J (L x) - x) = J (L x) - x := sub_eq_zero.mp hz
    dsimp only [l,lineAdditive_apply]
    rw [hi,sub_self]
  rw [map_sub,sub_eq_zero] at hh
  have ht : l (J (H x)) - l (J x) = Scalar.value u (H x) - Scalar.value u x :=
    (map_sub l _ _).symm.trans ((congrArg l (map_sub J _ _).symm).trans hh)
  rw [he,he,LinearMap.comp_apply,LinearMap.comp_apply]
  linear_combination (norm := ring_nf) ht
  simp [show (2 : F) = 0 by decide +kernel]

end Gruppen2048.Binary.Fourth.Flat.Joint
