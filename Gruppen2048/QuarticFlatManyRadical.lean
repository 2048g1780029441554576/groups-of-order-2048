module

public import Gruppen2048.QuarticFlatManyCocycle

/-! A fixed projection onto the radical of a middle quadratic form. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Many

open Third Third.Pairing

variable {e : ℕ} (q : Coeffs e)

def polar : Vec e →ₗ[F] Covec e where
  toFun x := lineAdditive (fun y => Scalar.form q x y + Scalar.form q y x) (by
    intro u v
    rw [Scalar.right,Scalar.left,add_add_add_comm])
  map_add' x y := by
    apply LinearMap.ext
    intro z
    simp only [lineAdditive_apply,LinearMap.add_apply,Scalar.left,Scalar.right]
    abel
  map_smul' t v := by
    apply LinearMap.ext
    intro w
    rcases scalar_cases t with rfl|rfl
    · simp only [RingHom.id_apply,zero_smul,LinearMap.zero_apply,lineAdditive_apply,
        (Scalar.normal q).left,(Scalar.normal q).right,zero_add]
    simp only [RingHom.id_apply,one_smul]

theorem polar_eq (x y) : polar q x y = Scalar.form q x y + Scalar.form q y x := rfl

theorem polar_symm (x y) : polar q x y = polar q y x := add_comm _ _

theorem diag_add (x y) : Scalar.value q (x+y) = Scalar.value q x + Scalar.value q y + polar q x y :=
  (Scalar.normal q).diagonal _ _

theorem diag_zero : Scalar.value q 0 = 0 := (Scalar.normal q).left _

noncomputable def rad : Vec e →ₗ[F] Vec e :=
  LinearMap.id - (dual_pseudoinverse (polar q)).choose.comp (polar q)

theorem rad_mem (x) : polar q (rad q x) = 0 := by
  rw [rad,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,map_sub,
    (dual_pseudoinverse (polar q)).choose_spec,sub_self]

theorem rad_id {x} (h : polar q x = 0) : rad q x = x := by
  rw [rad,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,h,map_zero,sub_zero]

noncomputable def flatPart := LinearMap.id - rad q

theorem flat_zero {x} (h : polar q x = 0) : flatPart q x = 0 := by
  rw [flatPart,LinearMap.sub_apply,LinearMap.id_apply,rad_id q h,sub_self]

theorem flat_sum (x) : flatPart q x + rad q x = x := sub_add_cancel _ _

noncomputable def bit : Covec e :=
  lineAdditive (fun x => Scalar.value q (rad q x)) (by
    intro x y
    rw [map_add,diag_add,rad_mem,LinearMap.zero_apply,add_zero])

theorem bit_eq (x) : bit q x = Scalar.value q (rad q x) := rfl

theorem bit_rad {x} (h : polar q x = 0) : bit q x = Scalar.value q x := by
  rw [bit_eq,rad_id q h]

theorem flat_diag (x) : Scalar.value q (flatPart q x) + bit q x = Scalar.value q x := by
  have hh := diag_add q (flatPart q x) (rad q x)
  rw [flat_sum,polar_symm,rad_mem,LinearMap.zero_apply,add_zero] at hh
  exact hh.symm

theorem bit_flat (x) : bit q (flatPart q x) = 0 := by
  rw [bit_eq,flatPart,LinearMap.sub_apply,LinearMap.id_apply,map_sub,rad_id q (rad_mem q x),
    sub_self,diag_zero]

end Gruppen2048.Binary.Fourth.Flat.Base.Many
