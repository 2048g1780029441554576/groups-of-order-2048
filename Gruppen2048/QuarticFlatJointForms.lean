module

public import Gruppen2048.QuarticFlatJointInvariant

/-! Factoring the number of compatible quadratic forms into symplectic structures and linear choices. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

variable {d e r k : ℕ} {g : BasisChange d} {X : Floor d r} {Q : Rows d k}
    {M : Marks d k} {H : BasisChange r} {K : BasisChange k} {S : Vec r →ₗ[F] Vec k}
    {q : Coeffs r}

abbrev Quadratics (M : Marks d k) (H : BasisChange r) (S : Vec r →ₗ[F] Vec k) :=
  {q : Coeffs r // Function.Injective (Base.Many.polar q) ∧ FormMove M q H S}

abbrev Choices (M : Marks d k) (H : BasisChange r) (S : Vec r →ₗ[F] Vec k) :=
  {l : Covec r // ∀ x, l (H x) + (M (S x)).2 = l x}

def asForm (u : Quadratics M H S) : Symplectic H :=
  ⟨_,u.property.1,u.property.2.preserves,_,rfl⟩

theorem form_fibre (M : Marks d k) (S : Vec r →ₗ[F] Vec k) (D : Symplectic H) :
    Nonempty ({q : Quadratics M H S // asForm q = D} ≃ Choices M H S) := by
  obtain ⟨q,hq,hi⟩ := invariant D
  let T := {u : Quadratics M H S // asForm u = D}
  have he (u : T) : Base.Many.polar u.val.val = Base.Many.polar q :=
    (congrArg Subtype.val u.property).trans hq.symm
  choose L hL using fun u : T => difference_linear (he u)
  have hl (u : T) : ∀ x, L u (H x) + (M (S x)).2 = L u x := by
    intro x
    have hh := u.val.property.2 x
    rw [hL,hL,hi,add_assoc] at hh
    exact add_left_cancel hh
  refine ⟨Equiv.ofBijective (fun u : T => (⟨L u,hl u⟩ : Choices M H S)) ⟨?_,?_⟩⟩
  · intro u v huv
    have hh : L u = L v := congrArg Subtype.val huv
    exact Subtype.ext (Subtype.ext (Scalar.ext fun x => by rw [hL,hL,hh]))
  intro l
  obtain ⟨z,hz,hz'⟩ := with_linear q l.val
  have hn : Function.Injective (Base.Many.polar z) := by rw [hz,hq]; exact D.property.1
  have hf : FormMove M z H S := by
    intro x
    rw [hz',hz',hi,add_assoc,l.property]
  let u : T := ⟨⟨z,hn,hf⟩,Subtype.ext (hz.trans hq)⟩
  refine ⟨u,Subtype.ext (LinearMap.ext fun x => ?_)⟩
  exact add_left_cancel ((hL u x).symm.trans (hz' x))

theorem forms_count (M : Marks d k) (H : BasisChange r) (S : Vec r →ₗ[F] Vec k) :
    Nat.card (Quadratics M H S) = Nat.card (Symplectic H) * Nat.card (Choices M H S) := by
  let := Module.finite_of_finite F (M := Covec r)
  let := Module.finite_of_finite F (M := Vec r →ₗ[F] Covec r)
  let := Fintype.ofFinite (Symplectic H)
  rw [card_total_fibers (asForm (H := H) (M := M) (S := S))]
  have he (D : Symplectic H) := Nat.card_congr (form_fibre M S D).some
  simp only [he,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card (α := Symplectic H)]

set_option Elab.async false in
#print axioms forms_count

end Gruppen2048.Binary.Fourth.Flat.Joint
