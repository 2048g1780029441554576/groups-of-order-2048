module

public import Gruppen2048.QuarticFlatJointLower

/-! A complement to the canonical lower coordinates gives a frame on every stratum of the prescribed rank. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

variable {d e r k : ℕ} {a : Base d e} {p : Base.Many.Data a}
    {b : Bundle d r k} {U : Coordinates e r k}

open Module

structure Adapted (p : Data a) (X : Floor d r) (U : Coordinates e r k) : Prop where
  lower : X.val = p.lower
  rows : ∀ v, (U (quad a.S v)).1 = read (axisRows X) v
  kernel : ∀ w, Base.Many.polar p.q w = 0 ↔ (U w).1 = 0

variable {X : Floor d r}

theorem Presents.adapted (h : Presents p b U) : Adapted p b.X U :=
  ⟨h.lower,fun v => congrArg Prod.fst (h.rows v),h.kernel⟩

theorem choose_left (p : Data a) (X : Floor d r) (hx : X.val = p.lower) :
    ∃ L : Vec e →ₗ[F] Vec r, (∀ v, L (quad a.S v) = read (axisRows X) v) ∧
      ∀ w, Base.Many.polar p.q w = 0 ↔ L w = 0 := by
  obtain ⟨L,hl⟩ := row_lift a (axisRows X) (by
    rw [axis_range,hx,← a.row_space]
    rintro _ ⟨l,_,rfl⟩
    exact ⟨l,rfl⟩)
  have he (z) : a.rowMap ((dualVec r z).comp L) = axisRows X z := by
    apply Scalar.ext
    intro v
    rw [a.row_eval,LinearMap.comp_apply,hl,read_value]
  have hs (l : Covec e) : (∀ w, Base.Many.polar p.q w = 0 → l w = 0) ↔
      ∃ z, (dualVec r z).comp L = l := by
    have hu := p.lower_mem (a.rowMap l)
    rw [← hx,← axis_range] at hu
    simp only [LinearMap.mem_range,← he,a.row_inj.eq_iff,exists_eq_right] at hu
    exact hu.symm
  refine ⟨L,hl,fun w => ⟨fun hw => ?_,fun hw => ?_⟩⟩
  · funext i
    have hu := (hs ((dualVec r (unit i)).comp L)).mpr ⟨_,rfl⟩ w hw
    rw [dual_unit] at hu
    exact hu
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff p.kernel w).mp
  intro l hl'
  obtain ⟨z,rfl⟩ := (hs l).mp ((Submodule.mem_dualAnnihilator _).mp hl')
  rw [LinearMap.comp_apply,hw,map_zero]

theorem adapted_exists (p : Data a) (hr : p.rank = r) (he : e = r + k) :
    ∃ (X : Floor d r) (U : Coordinates e r k), Adapted p X U := by
  let X : Floor d r := ⟨p.lower,(lower_dim p).trans hr⟩
  obtain ⟨L,hl,hk⟩ := choose_left p X rfl
  have hd : finrank F p.kernel = k := by
    have hh := p.rank_add
    rw [hr] at hh
    exact Nat.add_left_cancel (hh.trans he)
  let E := (finBasisOfFinrankEq F p.kernel hd).equivFun
  let R := (rad p.q).codRestrict p.kernel (fun x => rad_mem _ _)
  let W := L.prod (E.toLinearMap.comp R)
  have hi : Function.Injective W := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro w hw
    change (L w,E (R w)) = (0,0) at hw
    rw [Prod.mk.injEq] at hw
    have hh := E.injective (hw.2.trans (map_zero _).symm)
    exact (rad_id _ ((hk w).mpr hw.1)).symm.trans (congrArg Subtype.val hh)
  have hdim : finrank F (Vec e) = finrank F (Vec r × Vec k) := by simp [he,finrank_prod]
  exact ⟨X,LinearEquiv.ofBijective W ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi⟩,rfl,hl,hk⟩

theorem Adapted.free (h : Adapted p X U) : Free X (rowsOf a (right U)) := by
  intro z hz
  rw [h.lower,p.lower_mem] at hz
  obtain ⟨l,hl,he⟩ := hz
  have hh : l = (dualVec k z).comp (right U) := a.row_inj he
  rw [hh] at hl
  apply (dualVec k).injective
  rw [map_zero]
  apply LinearMap.ext
  intro w
  obtain ⟨v,hv⟩ := U.surjective (0,w)
  have hu := hl v ((h.kernel v).mpr (congrArg Prod.fst hv))
  change dualVec k z (U v).2 = 0 at hu
  rw [hv] at hu
  exact hu

end Gruppen2048.Binary.Fourth.Flat.Joint
