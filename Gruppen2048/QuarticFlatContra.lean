module

public import Gruppen2048.QuarticFlatMassAll
public import Gruppen2048.QuarticFlatIncidence

/-! Use the representatives on the dual space without assuming a transpose convention. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Code

open Third Third.Pairing

variable {d : ℕ}

noncomputable def coordinates (d : ℕ) : Covec d ≃ₗ[F] Vec d where
  toFun l i := l (unit i)
  invFun := covecOfVec
  left_inv l := by
    apply LinearMap.ext
    intro x
    rw [← vec_units x,map_sum,map_sum]
    simp only [map_smul,covecOfVec_unit]
  right_inv v := funext (covecOfVec_unit v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pulled (g : BasisChange d) : Covec d ≃ₗ[F] Covec d where
  toFun := pullForm g
  invFun := pullForm g.symm
  left_inv l := LinearMap.ext fun x => congrArg l (g.symm_apply_apply x)
  right_inv l := LinearMap.ext fun x => congrArg l (g.apply_symm_apply x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def dual (g : BasisChange d) : BasisChange d :=
  ((coordinates d).symm.trans (pulled g)).trans (coordinates d)

theorem dual_apply (g : BasisChange d) (l : Covec d) :
    dual g (coordinates d l) = coordinates d (pullForm g l) := by
  simp only [dual,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rfl

theorem dual_injective : Function.Injective (dual (d := d)) := by
  intro g h he
  have hh : g.symm = h.symm := by
    apply LinearEquiv.ext
    intro x
    funext i
    have hu := dual_apply g (coordForm i)
    rw [he,dual_apply] at hu
    exact (LinearMap.congr_fun ((coordinates d).injective hu) x).symm
  simpa using congrArg (fun k : BasisChange d => k.symm) hh

noncomputable def contra (d : ℕ) : BasisChange d ≃* BasisChange d where
  toEquiv := by
    let := finite_basis d
    exact Equiv.ofBijective dual (Finite.injective_iff_bijective.mp dual_injective)
  map_mul' g h := by
    change dual (g*h) = dual g * dual h
    apply LinearEquiv.ext
    intro x
    obtain ⟨l,rfl⟩ := (coordinates d).surjective x
    change dual (g*h) _ = dual g (dual h _)
    rw [dual_apply,dual_apply,dual_apply]
    rfl

theorem dual_columns {g : BasisChange d} {cs} (hg : Encodes g cs) :
    DualColumns ((contra d).symm g) cs := by
  let P := (contra d).symm g
  have he : dual P = g := (contra d).apply_symm_apply g
  refine ⟨hg.1,hg.2.1,fun i => ?_⟩
  have hi : i.val < cs.length := hg.1.symm ▸ i.isLt
  have hb : cs[i.val]! < 2^d := by
    simp only [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
    exact hg.2.1 _ (List.getElem_mem hi)
  apply unpack_inj hb (covec_bound _)
  rw [← hg.2.2]
  change g (unit i) = unpack d (covecCode (pullForm P (coordForm i)))
  rw [← he]
  have hc : coordinates d (coordForm i) = unit i := by
    funext j
    change (if j = i then (1 : F) else 0) = (if i = j then 1 else 0)
    simp [eq_comm]
  rw [← hc,dual_apply]
  exact funext fun j => (covec_unpack (pullForm P (coordForm i)) j).symm

end Gruppen2048.Binary.Fourth.Flat.Code
