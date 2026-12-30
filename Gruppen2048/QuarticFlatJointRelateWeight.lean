module

public import Gruppen2048.QuarticFlatJointRelateRows

/-! Preserving lift counts and quotient dimensions along a coordinated change. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Incidence

variable {d r k : ℕ} {g P : BasisChange d} {C C' : Covec d} {X X' : Floor d r}
    {K K' B : BasisChange k} {M M' : Marks d k} {Q Q' : Rows d k}

theorem Related.shear (h : Related g P C C' X X' K K' B M M')
    {q} (hq : q ∈ slack C M) : advance P q ∈ slack C' M' := by
  obtain ⟨T,ht⟩ := hq
  refine ⟨LinearEquiv.arrowCongr P B T,fun x hx => ?_⟩
  obtain ⟨x,rfl⟩ := P.surjective x
  rw [h.char] at hx
  rw [advance_value,LinearEquiv.arrowCongr_apply,P.symm_apply_apply,h.square,h.mark x hx,ht x hx]

theorem Related.space (h : Related g P C C' X X' K K' B M M') (hq : RowsMatch P B Q Q')
    {q} (hu : q ∈ supportSpace g C M ⊔ LinearMap.range Q) :
    advance P q ∈ supportSpace g C' M' ⊔ LinearMap.range Q' := by
  obtain ⟨u,hu',_,⟨z,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hu
  rw [map_add,← hq]
  refine Submodule.add_mem_sup ?_ (LinearMap.mem_range_self _ _)
  unfold supportSpace at hu' ⊢
  obtain ⟨_,⟨v,rfl⟩,w,hw,rfl⟩ := Submodule.mem_sup.mp hu'
  rw [map_add,shift_eq,map_sub,← advance_comm h.comm]
  exact Submodule.add_mem_sup ⟨advance P v,rfl⟩ (h.shear hw)

theorem Related.weight_eq (h : Related g P C C' X X' K K' B M M') (hq : RowsMatch P B Q Q') :
    weight g C M Q = weight g C' M' Q' := by
  let U := supportSpace g C M ⊔ LinearMap.range Q
  let V := supportSpace g C' M' ⊔ LinearMap.range Q'
  have he : U.map (advance P).toLinearMap = V := by
    apply le_antisymm
    · rintro _ ⟨q,hv,rfl⟩
      exact h.space hq hv
    intro q hv
    exact ⟨_,h.symm.space hq.symm hv,(advance P).apply_symm_apply q⟩
  have hh : Module.finrank F U = Module.finrank F V := by
    rw [← he]
    exact (Submodule.equivMapOfInjective _ (advance P).injective _).finrank_eq
  have hu := U.finrank_quotient_add_finrank
  have hv := V.finrank_quotient_add_finrank
  change 2 ^ Module.finrank F (Coeffs d ⧸ U) = 2 ^ Module.finrank F (Coeffs d ⧸ V)
  rw [hh] at hu
  exact congrArg (2 ^ ·) (Nat.add_right_cancel (hu.trans hv.symm))

theorem Related.lift_eq (h : Related g P C C' X X' K K' B M M') (hq : RowsMatch P B Q Q') :
    Nat.card (LiftRows g X M Q) = Nat.card (LiftRows g X' M' Q') := by
  let E : X.val ≃ X'.val :=
    Equiv.subtypeEquiv (advance P).toEquiv fun u => (h.lower u).symm
  apply Nat.card_congr
  refine Equiv.subtypeEquiv E fun z => ?_
  change _ ↔ changeCoeffs g 1 (Q' (squareVec M') + advance P z.val) =
    Q' (squareVec M') + advance P z.val
  rw [h.toMatch.squares,hq,← map_add,advance_comm h.comm,(advance P).injective.eq_iff]

theorem Related.equal (h : Related g P C C' X X' K K' B M M') :
    contribution g C X K M = contribution g C' X' K' M' := by
  refine tally_equiv h.valid _ _ fun y => ?_
  rw [h.lift_eq (h.valid_spec y),h.weight_eq (h.valid_spec y)]

set_option Elab.async false in
#print axioms Related.equal

end Gruppen2048.Binary.Fourth.Flat.Joint
