module

public import Gruppen2048.QuarticFlatIncStack

/-! Rank and kernel of the block matrix for an intersection. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Incidence

open Third Third.Pairing

variable {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {d m : ℕ} {A : V ≃ₗ[F] Vec d} {B : W ≃ₗ[F] Vec m}
    {Z : V →ₗ[F] W} {D : V →ₗ[F] V} {T : W →ₗ[F] W}
    {Y : Submodule F W} {xs ys zs ds ts : List ℕ}

def joint (Y : Submodule F W) (Z : V →ₗ[F] W) (D : V →ₗ[F] V) : (Y × V) →ₗ[F] W × V :=
  ((LinearMap.inl F W V).comp Y.subtype).coprod (Z.prod D)

theorem joint_iff (y : Y) (v : V) :
    (y,v) ∈ LinearMap.ker (joint Y Z D) ↔ y.val = Z v ∧ D v = 0 := by
  change (y.val + Z v,0 + D v) = ((0 : W),(0 : V)) ↔ _
  rw [Prod.mk.injEq,zero_add,← deltaWords_sub_eq_add,sub_eq_zero]

theorem joint_nulls (Y : Submodule F W) (Z : V →ₗ[F] W) (D : V →ₗ[F] V) :
    nulls (joint Y Z D) = meetSize (Y.comap Z) (LinearMap.ker D) := by
  let e : (Y.comap Z ⊓ LinearMap.ker D : Submodule F V) ≃ LinearMap.ker (joint Y Z D) := {
    toFun v := ⟨(⟨Z v.val,v.property.1⟩,v.val),(joint_iff _ _).mpr ⟨rfl,v.property.2⟩⟩
    invFun p := ⟨p.val.2,by
      obtain ⟨he,h⟩ := (joint_iff p.val.1 p.val.2).mp p.property
      exact ⟨show Z p.val.2 ∈ Y by rw [← he]; exact p.val.1.property,h⟩⟩
    left_inv _ := rfl
    right_inv p := Subtype.ext (Prod.ext (Subtype.ext
      ((joint_iff p.val.1 p.val.2).mp p.property).1.symm) rfl) }
  exact (Nat.card_congr e).symm

theorem joint_rank (hy : Span B Y ys) (hz : Cols A B Z zs) (hd : Cols A A D ds) :
    boundedRank (m+d) (ys ++ stack m zs ds) =
      Module.finrank F (LinearMap.range (joint Y Z D)) := by
  apply Fold.boundedRank_cat B.toLinearMap A.toLinearMap B.injective A.injective
  rw [values_append,Submodule.span_union,pad_span A hy,stack_span hz hd,joint,LinearMap.range_coprod,
    LinearMap.range_comp,Submodule.range_subtype,Submodule.map_sup]

theorem dim_codec (A : V ≃ₗ[F] Vec d) : Module.finrank F V = d := by
  rw [A.finrank_eq,Module.finrank_pi,Fintype.card_fin]

theorem count_eq [Finite V] [Finite W] (hy : Span B Y ys) (hz : Cols A B Z zs)
    (hd : Cols A A D ds) :
    count d m ys zs (boundedRank m ys) ds = meetSize (Y.comap Z) (LinearMap.ker D) := by
  rw [← joint_nulls,nulls_eq,Module.finrank_prod,dim_codec A,count,joint_rank hy hz hd,hy.rank,
    add_comm d]

end Gruppen2048.Binary.Fourth.Flat.Incidence
