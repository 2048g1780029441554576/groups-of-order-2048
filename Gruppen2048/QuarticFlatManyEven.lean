module

public import Gruppen2048.QuarticFlatManyWeight

/-! Removing hyperbolic planes proves even rank for an alternating pairing over the binary field. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Many

open Third Third.Pairing

open Module

theorem even_rank {V : Type} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (D : V →ₗ[F] Dual F V) (hs : ∀ x y, D x y = D y x) (ha : ∀ x, D x x = 0) :
    Even (finrank F (LinearMap.range D)) := by
  by_cases hz : D = 0
  · rw [hz,LinearMap.range_zero,finrank_bot]
    exact ⟨0,rfl⟩
  have hex : ∃ v w, D v w = 1 := by
    by_contra hn
    exact hz (LinearMap.ext fun v => LinearMap.ext fun w =>
      (scalar_cases (D v w)).resolve_right (fun h => hn ⟨v,w,h⟩))
  obtain ⟨v,w,hw⟩ := hex
  let L := (D v).prod (D w)
  have he : Function.Surjective L := by
    rintro ⟨a,b⟩
    refine ⟨a • w + b • v,?_⟩
    change (D v _,D w _) = _
    simp only [map_add,map_smul,hs w v,ha,hw,smul_eq_mul,mul_one,mul_zero,zero_add,add_zero]
  let R := LinearMap.ker L
  have hd : 2 + finrank F R = finrank F V := by
    have hh := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr he,finrank_top,finrank_prod,finrank_self] at hh
    exact hh
  let E := R.subtype.dualMap.comp (D.comp R.subtype)
  have hk : (LinearMap.ker E).map R.subtype = LinearMap.ker D := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      change D x.val = 0
      apply LinearMap.ext
      intro y
      let z := y + D v y • w + D w y • v
      have hzr : z ∈ R := by
        change (D v z,D w z) = (0,0)
        simp only [z,map_add,map_smul,hs w v,ha,hw,smul_eq_mul,mul_one,mul_zero,
          add_zero,tensor_add_self]
      have h1 : (D v x.val,D w x.val) = (0,0) := x.property
      have h2 : D x.val z = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) (⟨z,hzr⟩ : R)
      rw [Prod.mk.injEq] at h1
      simp only [z,map_add,map_smul,hs x.val w,hs x.val v,h1.1,h1.2,smul_zero,add_zero] at h2
      exact h2
    intro x hx
    have hh := LinearMap.mem_ker.mp hx
    have hu : x ∈ R := by
      change (D v x,D w x) = (0,0)
      rw [hs v x,hs w x,hh,LinearMap.zero_apply,LinearMap.zero_apply]
    refine ⟨⟨x,hu⟩,LinearMap.mem_ker.mpr ?_,rfl⟩
    apply LinearMap.ext
    intro y
    exact LinearMap.congr_fun hh y.val
  have heq : finrank F (LinearMap.ker E) = finrank F (LinearMap.ker D) := by
    rw [← hk]
    exact (Submodule.equivMapOfInjective _ R.subtype_injective _).finrank_eq
  have hd' := D.finrank_range_add_finrank_ker
  have he' := E.finrank_range_add_finrank_ker
  have hdec : finrank F R < finrank F V := by omega
  obtain ⟨n,hn⟩ := even_rank E (fun x y => hs x.val y.val) (fun x => ha x.val)
  exact ⟨n+1,by omega⟩
termination_by finrank F V
decreasing_by exact hdec

end Gruppen2048.Binary.Fourth.Flat.Base.Many
