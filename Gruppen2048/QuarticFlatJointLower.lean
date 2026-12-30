module

public import Gruppen2048.QuarticFlatJointRealize

/-! The first coordinate of any presentation is determined by the intrinsic lower space. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

variable {d e r k : ℕ} {a : Base d e} {p : Base.Many.Data a}
    {b : Bundle d r k} {U : Coordinates e r k}

open Module

theorem lower_dim (p : Data a) : finrank F p.lower = p.rank := by
  rw [← p.axes_eq,← (Submodule.equivMapOfInjective _ a.pure_inj _).finrank_eq,p.axes_rank]

abbrev left (U : Coordinates e r k) :=
  (LinearMap.fst F (Vec r) (Vec k)).comp U.toLinearMap

abbrev right (U : Coordinates e r k) :=
  (LinearMap.snd F (Vec r) (Vec k)).comp U.toLinearMap

theorem Presents.rank (h : Presents p b U) : p.rank = r := by
  have hh : LinearMap.ker (left U) = p.kernel := by
    ext x; exact (h.kernel x).symm
  have hi : Function.Surjective (left U) := fun x => ⟨U.symm (x,0),
    congrArg Prod.fst (U.apply_symm_apply _)⟩
  have hd := (left U).finrank_range_add_finrank_ker
  rw [hh,LinearMap.range_eq_top.mpr hi,finrank_top,finrank_pi,finrank_pi,
    Fintype.card_fin,Fintype.card_fin] at hd
  exact Nat.add_right_cancel (p.rank_add.trans hd.symm)

theorem Presents.lower (h : Presents p b U) : b.X.val = p.lower := by
  apply Submodule.eq_of_le_of_finrank_eq _ (b.X.property.trans ((lower_dim p).trans h.rank).symm)
  rw [← axis_range b.X]
  rintro _ ⟨z,rfl⟩
  apply (p.lower_mem _).mpr
  refine ⟨(dualVec r z).comp (left U),fun w hw => ?_,Scalar.ext fun v => ?_⟩
  · change dualVec r z (U w).1 = 0
    rw [(h.kernel _).mp hw,map_zero]
  rw [a.row_eval,read_value]
  exact congrArg (dualVec r z) (congrArg Prod.fst (h.rows v))

theorem Presents.left_unique {b' : Bundle d r k} {V : Coordinates e r k}
    (h : Presents p b U) (h' : Presents p b' V) : left U = left V := by
  have hx : b.X = b'.X := Subtype.ext (h.lower.trans h'.lower.symm)
  apply middleMatch_ext a.S
  intro x
  change (U _).1 = (V _).1
  rw [h.rows,h'.rows,hx]

theorem Presents.of_key (hr : 0 < r) (he : e = r + k) (h : b.key hr he = p.key) :
    ∃ U, Presents p b U := by
  obtain ⟨a',p',V,hv⟩ := b.realize hr he
  obtain ⟨B,hB⟩ := Base.Many.key_eq.mp (h.symm.trans (hv.key hr he))
  have hc : a'.C = a.C := LinearMap.ext (fun x => hB.char x)
  refine ⟨B.trans V,hc.symm.trans hv.char,fun v => ?_,fun w => ?_,fun x hx w hw => ?_⟩
  · rw [LinearEquiv.trans_apply,hB.preserves]
    exact hv.rows v
  · rw [← hB.square,hv.square,LinearEquiv.trans_apply]
  have hx' : a'.C x = 0 := by rw [hc,hx]
  exact (hB.mark x hx w hw).symm.trans (hv.mark x hx' _ (rad_map hB.square hw))

theorem Presents.unique {V : Coordinates e r k}
    (h : Presents p b U) (h' : Presents p b V) : U = V := by
  have hr : right U = right V := by
    apply middleMatch_ext a.S
    intro x
    exact congrArg Prod.snd ((h.rows x).trans (h'.rows x).symm)
  exact LinearEquiv.ext fun w => Prod.ext (LinearMap.congr_fun (h.left_unique h') w)
    (LinearMap.congr_fun hr w)

end Gruppen2048.Binary.Fourth.Flat.Joint
