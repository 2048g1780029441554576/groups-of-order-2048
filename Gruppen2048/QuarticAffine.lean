module

public import Gruppen2048.QuarticFibre

/-! The number of solutions of a single affine fixed point equation
modulo a stable subspace. The obstruction is membership in the sum of
the subspace and the image of the linear difference. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth

open Third Third.Interval

variable {W : Type} [AddCommGroup W] [Module F W]
    (N : Submodule F W) (D : W →ₗ[F] W) (h : N ≤ N.comap D)

theorem affine_range :
    (LinearMap.range (N.mapQ N D h)).comap N.mkQ = N ⊔ LinearMap.range D := by
  rw [Submodule.range_mapQ,Submodule.comap_map_mkQ]

theorem affine_dimension [Module.Finite F W] :
    Module.finrank F (LinearMap.ker (N.mapQ N D h)) =
      Module.finrank F W - Module.finrank F ↥(N ⊔ LinearMap.range D) := by
  let X := N.mapQ N D h
  let R := LinearMap.range X
  let π := R.mkQ.comp N.mkQ
  have hk : LinearMap.ker π = N ⊔ LinearMap.range D := by
    rw [show LinearMap.ker π = (LinearMap.ker R.mkQ).comap N.mkQ from rfl,Submodule.ker_mkQ]
    exact affine_range N D h
  have hr : LinearMap.range π = ⊤ :=
    LinearMap.range_eq_top.mpr (R.mkQ_surjective.comp N.mkQ_surjective)
  have he := LinearMap.finrank_range_add_finrank_ker π
  rw [hr,finrank_top,hk] at he
  rw [← he,Nat.add_sub_cancel]
  have hx := LinearMap.finrank_range_add_finrank_ker X
  have hy := Submodule.finrank_quotient_add_finrank R
  change Module.finrank F (LinearMap.ker X) = Module.finrank F ((W ⧸ N) ⧸ R)
  exact Nat.add_right_cancel ((add_comm _ _).trans (hx.trans hy.symm))

def translateKernel (D : W →ₗ[F] W) (x : W) :
    LinearMap.ker D ≃ {y : W // D y = D x} where
  toFun z := ⟨z.val+x,by rw [map_add,LinearMap.mem_ker.mp z.property,zero_add]⟩
  invFun y := ⟨y.val-x,LinearMap.mem_ker.mpr (by rw [map_sub,y.property,sub_self])⟩
  left_inv z := Subtype.ext (add_sub_cancel_right _ _)
  right_inv y := Subtype.ext (sub_add_cancel _ _)

def FixedAffine (N : Submodule F W) (D : W →ₗ[F] W) (h : N ≤ N.comap D)
    (b : W) (x : W ⧸ N) : Prop :=
  N.mapQ N D h x = N.mkQ (-b)

theorem fixedAffine_mk (b x : W) : FixedAffine N D h b (N.mkQ x) ↔ b + D x ∈ N := by
  change N.mkQ (D x) = N.mkQ (-b) ↔ _
  rw [Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq,sub_neg_eq_add,add_comm]

theorem affine_card [Module.Finite F W] (b : W)
    [Decidable (b ∈ N ⊔ LinearMap.range D)] :
    Nat.card {x : W ⧸ N // FixedAffine N D h b x} =
      if b ∈ N ⊔ LinearMap.range D then
        2 ^ (Module.finrank F W - Module.finrank F ↥(N ⊔ LinearMap.range D)) else 0 := by
  have hb : N.mkQ (-b) ∈ LinearMap.range (N.mapQ N D h) ↔ b ∈ N ⊔ LinearMap.range D := by
    rw [← affine_range N D h,Submodule.mem_comap,map_neg,Submodule.neg_mem_iff]
  split
  next hmem =>
    obtain ⟨x,hx⟩ := hb.mpr hmem
    unfold FixedAffine
    rw [← hx,← Nat.card_congr (translateKernel _ x),card_eq_two_pow_finrank,affine_dimension]
  next hn =>
    have : IsEmpty {x : W ⧸ N // FixedAffine N D h b x} :=
      ⟨fun x => hn (hb.mp ⟨x.val,x.property⟩)⟩
    exact Nat.card_of_isEmpty

end Gruppen2048.Binary.Fourth
