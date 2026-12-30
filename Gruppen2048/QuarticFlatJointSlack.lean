module

public import Gruppen2048.QuarticFlatJointStable

/-! The radical shear space in the coordinates used by the simultaneous rank test. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

variable {d e r k : ℕ} {a : Base d e} {p : Base.Many.Data a}
    {b : Bundle d r k} {U : Coordinates e r k}
    {g : BasisChange d} {H : BasisChange r} {K : BasisChange k}
    {S : Vec r →ₗ[F] Vec k}

def slack (C : Covec d) (M : Marks d k) : Submodule F (Coeffs d) where
  carrier := {q | ∃ T : Vec d →ₗ[F] Vec k, ∀ v, C v = 0 →
    Scalar.value q v = (M (T v)).2 + (M (T v)).1 v}
  zero_mem' := ⟨0,fun _ _ => by simp [Scalar.value,Third.diag_zero]⟩
  add_mem' := by
    rintro u v ⟨T,ht⟩ ⟨U,hu⟩
    refine ⟨T+U,fun x hx => ?_⟩
    rw [Scalar.add,ht x hx,hu x hx,LinearMap.add_apply,map_add,Prod.snd_add,Prod.fst_add,
      LinearMap.add_apply,add_add_add_comm]
  smul_mem' := by
    rintro c u ⟨T,ht⟩
    refine ⟨c • T,fun x hx => ?_⟩
    rw [Scalar.scale,ht x hx,LinearMap.smul_apply,map_smul,mul_add]
    rfl

theorem Presents.space (h : Presents p b U) :
    p.space = slack b.C b.M ⊔ LinearMap.range b.Q := by
  ext q
  rw [p.mem_space,Submodule.mem_sup]
  constructor
  · rintro ⟨T,L,ht⟩
    let t := (right U).comp ((rad p.q).comp T)
    let z := Code.coordinates k (L.comp (radIn U))
    refine ⟨q - b.Q z,⟨t,fun v hv => ?_⟩,_,⟨z,rfl⟩,sub_add_cancel _ _⟩
    rw [← h.char] at hv
    have hh := h.adapted.recover (p.axis v hv)
    rw [h.rows] at hh
    have he : Scalar.value (b.Q z) v = L (quad a.S v) := by
      rw [read_value]
      dsimp only [z,dualVec]
      rw [LinearEquiv.symm_apply_apply,LinearMap.comp_apply,hh]
    have hs : bit p.q (T v) = (b.M (t v)).2 :=
      (bit_rad _ (rad_mem p.q (T v))).symm.trans (h.bit_eq (rad_mem _ _))
    rw [Scalar.sub,he,ht v hv,add_sub_cancel_right,hs,← p.n_rad v (T v),
      h.mark _ hv _ (rad_mem _ _)]
    rfl
  rintro ⟨u,⟨t,ht⟩,_,⟨z,rfl⟩,rfl⟩
  refine ⟨(radIn U).comp t,(dualVec k z).comp (right U),fun v hv => ?_⟩
  have hh := h.adapted.rad (t v)
  rw [Scalar.add,ht _ (h.char ▸ hv),read_value,LinearMap.comp_apply,
    h.bit_eq hh,h.mark _ hv _ hh,rad_eq]
  change _ = _ + dualVec k z (U (quad a.S v)).2
  rw [h.rows]

noncomputable def supportSpace (g : BasisChange d) (C : Covec d) (M : Marks d k) :=
  LinearMap.range (Incidence.shift g) ⊔ slack C M

noncomputable def weight (g : BasisChange d) (C : Covec d) (M : Marks d k) (Q : Rows d k) :=
  2 ^ Module.finrank F (Coeffs d ⧸ (supportSpace g C M ⊔ LinearMap.range Q))

theorem Presents.weight (h : Presents p b U) (g : BasisChange d) :
    p.weight g = Joint.weight g b.C b.M b.Q := by
  rw [Data.weight,h.space,Joint.weight,supportSpace,sup_comm (a := slack _ _ ⊔ _),sup_assoc]

end Gruppen2048.Binary.Fourth.Flat.Joint
