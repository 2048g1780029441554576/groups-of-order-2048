module

public import Gruppen2048.QuarticFlatPacketTotal
public import Gruppen2048.CubicMomentSpace

/-! Cardinalities of the preimages in the invariant-plane incidence sum. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Incidence

open Third

variable {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module F V] [Module F W]
    [Finite V] [Finite W]

theorem preimage_card (T : V →ₗ[F] W) (X : Submodule F W) :
    Nat.card {v : V // T v ∈ X} * Nat.card (LinearMap.range T) =
      Nat.card (X ⊓ LinearMap.range T : Submodule F W) * Nat.card V := by
  let R := LinearMap.range T
  let Y := X.comap R.subtype
  let f : Y ≃ (X ⊓ R : Submodule F W) := {
    toFun y := ⟨y.val.val,y.property,y.val.property⟩
    invFun y := ⟨⟨y.val,y.property.2⟩,y.property.1⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [← Nat.card_congr f]
  exact Moment.comap_card T.rangeRestrict (map_add _) (by
    rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩) Y.toAddSubgroup

theorem preimage_rank (T : V →ₗ[F] W) (X : Submodule F W) :
    Nat.card {v : V // T v ∈ X} = Nat.card (X ⊓ LinearMap.range T : Submodule F W) *
      2 ^ (Module.finrank F V - Module.finrank F (LinearMap.range T)) := by
  have hh := preimage_card T X
  have hp : 0 < Nat.card (LinearMap.range T) := Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_right hp
  rw [hh,mul_assoc]
  apply congrArg (_ * ·)
  rw [Module.natCard_eq_pow_finrank (K := F) (V := V),
    Module.natCard_eq_pow_finrank (K := F) (V := LinearMap.range T),Nat.card_zmod,← pow_add,
    Nat.sub_add_cancel (by have := T.finrank_range_add_finrank_ker; omega)]

end Gruppen2048.Binary.Fourth.Flat.Incidence

#print axioms Gruppen2048.Binary.Fourth.Flat.Incidence.preimage_rank
