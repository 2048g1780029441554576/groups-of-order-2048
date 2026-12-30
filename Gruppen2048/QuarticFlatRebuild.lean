module

public import Gruppen2048.QuarticFlatFactors
public import Gruppen2048.CubicMiddleMatch
public import Gruppen2048.CubicMiddleAll
public import Gruppen2048.CubicMovedSpace

/-! Recover the unique middle basis change from an invariant plane and the remaining row modulo that plane. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Pattern

open Third Third.Pairing

variable {d e : ℕ} {a a' : Base d e} {b : Pattern a} {b' : Pattern a'}
    {g : BasisChange d} {B : BasisChange e}

theorem lower_moves (hc : pullForm g a.C = a'.C)
    (hp : ∀ l ∈ b.plane, pullForm g l ∈ b'.plane) : movedSpace g b.lower ≤ b'.lower := by
  rw [← b.lower_eq]
  rintro _ ⟨_,⟨l,hl,rfl⟩,rfl⟩
  change changeColumns g 1 (productCol a.C l) ∈ b'.lower
  rw [change_productCol,hc]
  exact hp _ hl

theorem middle_moves (hc : pullForm g a.C = a'.C)
    (hp : ∀ l ∈ b.plane, pullForm g l ∈ b'.plane)
    (hr : changeCoeffs g 1 b.row - b'.row ∈ b'.lower) :
    movedSpace g (middleSpace a.S) = middleSpace a'.S := by
  apply Submodule.eq_of_le_of_finrank_eq
  · have hl := lower_moves hc hp
    rw [b.middle_eq,b'.middle_eq,movedSpace,Submodule.map_sup]
    refine sup_le (hl.trans le_sup_left) ?_
    rw [Submodule.map_span,Set.image_singleton]
    apply Submodule.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    exact Submodule.mem_sup.mpr ⟨_,hr,_,Submodule.subset_span (Set.mem_singleton _),
      sub_add_cancel _ _⟩
  rw [movedSpace_dim,middle_finrank,middle_finrank]

theorem rebuild (hc : pullForm g a.C = a'.C)
    (hp : ∀ l ∈ b.plane, pullForm g l ∈ b'.plane)
    (hr : changeCoeffs g 1 b.row - b'.row ∈ b'.lower) :
    ∃! B : BasisChange e, (∀ x, B (quad a.S x) = quad a'.S (g x)) ∧ B b.r = b'.r := by
  obtain ⟨B,hB,hu⟩ := (middle_match_iff_unique a.S a'.S g).mp (middle_moves hc hp hr)
  have he (l : Covec e) : changeCoeffs g 1 (a.rowMap l) = a'.rowMap (pullForm B l) := by
    apply Scalar.ext
    intro v
    obtain ⟨x,rfl⟩ := g.surjective v
    change toField (diag (changeColumns g 1 _) (g x)) = _
    rw [changeColumns_diag,a'.row_eval,← hB]
    exact (a.row_eval l x).trans (congrArg l (B.symm_apply_apply _)).symm
  have ht (l : Covec e) (h : l b.r = 0) : l (B.symm b'.r) = 0 := by
    have hm : a.rowMap l ∈ b.lower := (b.lower_mem _).mpr ⟨l,h,rfl⟩
    have hh := lower_moves hc hp (Submodule.mem_map_of_mem hm)
    rw [he] at hh
    obtain ⟨m,hm,hm'⟩ := (b'.lower_mem _).mp hh
    rw [a'.row_inj hm'] at hm
    exact hm
  have h1 : b.l (B.symm b'.r) = 1 := by
    change changeCoeffs g 1 (a.rowMap b.l) - a'.rowMap b'.l ∈ b'.lower at hr
    rw [he,← map_sub] at hr
    obtain ⟨m,hm,hm'⟩ := (b'.lower_mem _).mp hr
    rw [a'.row_inj hm',LinearMap.sub_apply,b'.lr] at hm
    exact sub_eq_zero.mp hm
  refine ⟨B,⟨hB,?_⟩,fun C h => hu C h.1⟩
  apply B.symm.injective
  rw [B.symm_apply_apply]
  funext i
  let l := coordForm i
  have hh := ht (l-l b.r • b.l) (by
    rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,b.lr,mul_one,sub_self])
  rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,h1,mul_one] at hh
  exact (sub_eq_zero.mp hh).symm

end Gruppen2048.Binary.Fourth.Flat.Base.Pattern
