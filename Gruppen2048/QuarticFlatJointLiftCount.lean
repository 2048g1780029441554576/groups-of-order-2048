module

public import Gruppen2048.QuarticFlatJointClassify

/-! Frames with prescribed first projection are a radical basis change and a shear. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

variable {d e r k : ℕ} {a : Base d e} {p : Base.Many.Data a}
    {b : Bundle d r k} {U : Coordinates e r k}

abbrev Slices (U : Coordinates e r k) := {V : Coordinates e r k // left V = left U}

theorem slice_fst (V : Slices U) (x) : (V.val x).1 = (U x).1 :=
  LinearMap.congr_fun V.property x

noncomputable def lowerBlock (V : Slices U) : BasisChange k := by
  let L := (right V.val).comp (radIn U)
  have hi : Function.Injective L := by
    intro x y he
    have hh : V.val (radIn U x) = V.val (radIn U y) := by
      refine Prod.ext ?_ he
      rw [slice_fst,slice_fst,rad_eq,rad_eq]
    exact congrArg Prod.snd ((rad_eq U x).symm.trans
      ((congrArg U (V.val.injective hh)).trans (rad_eq U y)))
  exact LinearEquiv.ofBijective L ⟨hi,LinearMap.surjective_of_injective hi⟩

noncomputable def shearBlock (V : Slices U) := (right V.val).comp (topIn U)

theorem slice_snd (V : Slices U) (w) :
    (V.val w).2 = shearBlock V (U w).1 + lowerBlock V (U w).2 := by
  exact (congrArg (right V.val) (split_eq U w).symm).trans (map_add _ _ _)

noncomputable def block (H : Vec r →ₗ[F] Vec k) (B : BasisChange k) :
    (Vec r × Vec k) ≃ₗ[F] (Vec r × Vec k) where
  toFun x := (x.1,H x.1 + B x.2)
  invFun x := (x.1,B.symm (x.2 - H x.1))
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by
    refine Prod.ext rfl ?_
    change H (x.1+y.1) + B (x.2+y.2) = H x.1 + B x.2 + (H y.1 + B y.2)
    rw [map_add,map_add,add_add_add_comm]
  map_smul' c x := by
    refine Prod.ext rfl ?_
    change H (c • x.1) + B (c • x.2) = c • (H x.1 + B x.2)
    rw [map_smul,map_smul,smul_add]

noncomputable def slice_equiv (U : Coordinates e r k) :
    Slices U ≃ (Vec r →ₗ[F] Vec k) × BasisChange k where
  toFun V := (shearBlock V,lowerBlock V)
  invFun b := ⟨U.trans (block b.1 b.2),rfl⟩
  left_inv V := Subtype.ext (LinearEquiv.ext fun x =>
    Prod.ext (slice_fst V x).symm (slice_snd V x).symm)
  right_inv b := by
    apply Prod.ext
    · apply LinearMap.ext
      intro x
      change b.1 (U (topIn U x)).1 + b.2 (U (topIn U x)).2 = _
      rw [top_eq,map_zero,add_zero]
    apply LinearEquiv.ext
    intro x
    change b.1 (U (radIn U x)).1 + b.2 (U (radIn U x)).2 = _
    rw [rad_eq,map_zero,zero_add]

theorem Adapted.slice {X : Floor d r} (h : Adapted p X U) (V : Slices U) :
    Adapted p X V.val :=
  ⟨h.lower,fun v => (slice_fst V _).trans (h.rows v),fun w => by rw [slice_fst,h.kernel]⟩

end Gruppen2048.Binary.Fourth.Flat.Joint
