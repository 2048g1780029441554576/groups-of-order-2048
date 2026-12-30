module

public import Gruppen2048.QuarticFlatJointRelate

/-! Invariance of the radical rows and the restricted cubic law under changes of basis. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Incidence

variable {d r k : ℕ} {g P : BasisChange d} {C C' : Covec d} {X X' : Floor d r}
    {K K' B : BasisChange k} {M M' : Marks d k} {Q Q' : Rows d k}

def RowsMatch (P : BasisChange d) (B : BasisChange k) (Q Q' : Rows d k) :=
  ∀ z, Q' (Code.dual B z) = advance P (Q z)

theorem RowsMatch.symm (h : RowsMatch P B Q Q') : RowsMatch P.symm B.symm Q' Q := by
  intro z
  change Q (Code.dual B⁻¹ z) = (advance P).symm (Q' z)
  rw [dual_inv]
  obtain ⟨z,rfl⟩ := (Code.dual B).surjective z
  change Q ((Code.dual B).symm (Code.dual B z)) = _
  rw [h,LinearEquiv.symm_apply_apply,(advance P).symm_apply_apply]

theorem RowsMatch.read_eq (h : RowsMatch P B Q Q') (x) : read Q' (P x) = B (read Q x) := by
  have he (z) : dualVec k z (read Q' (P x)) = dualVec k z (B (read Q x)) := by
    obtain ⟨z,rfl⟩ := (Code.dual B).surjective z
    rw [← read_value,h,advance_value,read_value,dual_value,B.symm_apply_apply]
  funext i
  have hh := he (unit i)
  rw [dual_unit] at hh
  exact hh

theorem Related.law (h : Related g P C C' X X' K K' B M M') (hq : RowsMatch P B Q Q')
    (hl : partialLaw C (expand (markArray M Q))) :
    partialLaw C' (expand (markArray M' Q')) := by
  intro x y hx hy
  obtain ⟨x,rfl⟩ := P.surjective x
  obtain ⟨y,rfl⟩ := P.surjective y
  rw [h.char] at hx hy
  have he := hl x y hx hy
  simp only [Third.Pairing.Fold.test,tensorPol,← map_add P,mark_eval,hq.read_eq,Prod.snd_sub,Prod.fst_sub,
    LinearMap.sub_apply,h.square,h.mark x hx,h.mark y hy] at he ⊢
  exact he

theorem Related.rows (h : Related g P C C' X X' K K' B M M') (hq : RowsMatch P B Q Q')
    (hv : Free X Q ∧ Congruent g X Q K ∧ partialLaw C (expand (markArray M Q))) :
    Free X' Q' ∧ Congruent g X' Q' K' ∧ partialLaw C' (expand (markArray M' Q')) := by
  refine ⟨?_,?_,h.law hq hv.2.2⟩
  · intro z hz
    obtain ⟨z,rfl⟩ := (Code.dual B).surjective z
    rw [hq,h.lower] at hz
    rw [hv.1 z hz,map_zero]
  intro z
  obtain ⟨z,rfl⟩ := (Code.dual B).surjective z
  rw [hq,h.dual,hq,advance_comm h.comm,← map_sub,h.lower]
  exact hv.2.1 z

noncomputable def Related.valid (h : Related g P C C' X X' K K' B M M') :
    Valid g C X K M ≃ Valid g C' X' K' M' :=
  Equiv.subtypeEquiv (LinearEquiv.arrowCongr (Code.dual B) (advance P)).toEquiv (fun Q => by
    have he : RowsMatch P B Q (LinearEquiv.arrowCongr (Code.dual B) (advance P) Q) := by
      intro z
      rw [LinearEquiv.arrowCongr_apply,LinearEquiv.symm_apply_apply]
    exact ⟨h.rows he,h.symm.rows he.symm⟩)

theorem Related.valid_spec (h : Related g P C C' X X' K K' B M M') (y : Valid g C X K M) :
    RowsMatch P B y.val (h.valid y).val := by
  intro z
  change advance P (y.val ((Code.dual B).symm (Code.dual B z))) = _
  rw [LinearEquiv.symm_apply_apply]

end Gruppen2048.Binary.Fourth.Flat.Joint
