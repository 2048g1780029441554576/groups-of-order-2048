module

public import Gruppen2048.QuarticFlatRowMap

/-! The annihilator of the radical yields a plane of linear factors and one independent quadratic row. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Pattern

open Third Third.Pairing

variable {d e : ℕ} {a : Base d e} (b : Pattern a)

def test : Covec e →ₗ[F] F where
  toFun l := l b.r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def lower : Submodule F (Coeffs d) := (LinearMap.ker b.test).map a.rowMap

def plane : Submodule F (Covec d) := b.lower.comap (pureLinear a.C)

theorem lower_mem (q : Coeffs d) :
    q ∈ b.lower ↔ ∃ l : Covec e, l b.r = 0 ∧ a.rowMap l = q := Iff.rfl

theorem lower_le : b.lower ≤ LinearMap.range (pureLinear a.C) := by
  rintro _ ⟨l,hl,rfl⟩
  apply a.divide_rows
  intro v hv
  rcases b.axis v hv with h|h
  · rw [h,map_zero]
  rw [h]; exact hl

theorem lower_eq : b.plane.map (pureLinear a.C) = b.lower := by
  rw [plane,Submodule.map_comap_eq,inf_eq_right.mpr b.lower_le]

theorem lower_rank : Module.finrank F b.lower + 1 = e := by
  have hh : Function.Surjective b.test := fun c => ⟨c • b.l,by
    change c * b.l b.r = c
    rw [b.lr,mul_one]⟩
  have he := b.test.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hh,finrank_top,Module.finrank_self,Subspace.dual_finrank_eq,
    Module.finrank_pi,Fintype.card_fin] at he
  rw [lower,← (Submodule.equivMapOfInjective _ a.row_inj _).finrank_eq,add_comm]
  exact he

theorem plane_rank : Module.finrank F b.plane + 1 = e := by
  have hh := b.lower_rank
  rwa [← b.lower_eq,← (Submodule.equivMapOfInjective _ a.pure_inj _).finrank_eq] at hh

theorem plane_two (he : e = 3) : Module.finrank F b.plane = 2 := by
  have := b.plane_rank
  omega

theorem outside : b.row ∉ b.lower := by
  intro h
  obtain ⟨l,hl,he⟩ := (b.lower_mem _).mp h
  have ht : l = b.l := a.row_inj he
  exact zero_ne_one (hl.symm.trans (ht ▸ b.lr))

theorem middle_eq : middleSpace a.S = b.lower ⊔ Submodule.span F {b.row} := by
  rw [← a.row_space]
  apply le_antisymm
  · rintro _ ⟨l,rfl⟩
    refine Submodule.mem_sup.mpr ⟨_,(b.lower_mem _).mpr ⟨l-l b.r • b.l,?_,rfl⟩,
      _,Submodule.mem_span_singleton.mpr ⟨l b.r,rfl⟩,?_⟩
    · rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,b.lr,mul_one,sub_self]
    change a.rowMap _ + l b.r • a.rowMap b.l = _
    rw [map_sub,map_smul,sub_add_cancel]
  exact sup_le (fun _ ⟨l,_,hl⟩ => ⟨l,hl⟩) (Submodule.span_le.mpr
    (Set.singleton_subset_iff.mpr ⟨b.l,rfl⟩))

end Gruppen2048.Binary.Fourth.Flat.Base.Pattern
