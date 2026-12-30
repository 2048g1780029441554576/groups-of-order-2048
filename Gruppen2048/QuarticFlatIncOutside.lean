module

public import Gruppen2048.QuarticFlatIncEquiv

/-! Count outside a subspace and pull intersections back through embeddings. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Incidence

open Third Third.Pairing

variable {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {X Y : Submodule F V} {Z : V →ₗ[F] W}

abbrev Outside (X Y : Submodule F V) := {v : V // v ∈ Y ∧ v ∉ X}

theorem outside_card [Finite V] (h : X ≤ Y) :
    Nat.card (Outside X Y) + Nat.card X = Nat.card Y := by
  let e : {a : Y // a.val ∈ X} ≃ X :=
    ⟨fun a => ⟨_,a.property⟩,fun a => ⟨⟨_,h a.property⟩,a.property⟩,fun _ => rfl,fun _ => rfl⟩
  let f : {a : Y // a.val ∉ X} ≃ Outside X Y :=
    ⟨fun a => ⟨_,a.val.property,a.property⟩,fun a => ⟨⟨_,a.property.1⟩,a.property.2⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [← Nat.card_congr e,← Nat.card_congr f,add_comm]
  exact (card_split (fun a : Y => a.val ∈ X)).symm

theorem outside_dvd [Finite V] (h : X ≤ Y) : Nat.card X ∣ Nat.card (Outside X Y) := by
  have hd : Nat.card X ∣ Nat.card Y := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := X),Module.natCard_eq_pow_finrank (K := F) (V := Y)]
    exact pow_dvd_pow (Nat.card F) (Submodule.finrank_mono h)
  rw [← outside_card h] at hd
  simpa only [Nat.add_sub_cancel] using Nat.dvd_sub hd (dvd_refl (Nat.card X))

theorem meet_map (h : Function.Injective Z) (X : Submodule F V) (S : Submodule F W) :
    meetSize (X.map Z) S = meetSize (S.comap Z) X := by
  have he : (X.map Z ⊓ S : Submodule F W) = (S.comap Z ⊓ X : Submodule F V).map Z := by
    ext y
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hs⟩
      exact ⟨x,⟨hs,hx⟩,rfl⟩
    rintro ⟨x,⟨hs,hx⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,hs⟩
  rw [meetSize,he,← Nat.card_congr (Submodule.equivMapOfInjective _ h _).toEquiv]
  rfl

theorem nulls_res (T : V →ₗ[F] W) (X : Submodule F V) :
    nulls (T.comp X.subtype) = meetSize X (LinearMap.ker T) := by
  let e : LinearMap.ker (T.comp X.subtype) ≃ (X ⊓ LinearMap.ker T : Submodule F V) :=
    ⟨fun x => ⟨_,x.val.property,x.property⟩,fun x => ⟨⟨_,x.property.1⟩,x.property.2⟩,
      fun _ => rfl,fun _ => rfl⟩
  exact Nat.card_congr e

variable {d : ℕ} {P : BasisChange d}

theorem fixed_floor (c : Character P) (J : Plane (drift P)) :
    Nat.card (floorSpace c.val J ⊓ LinearMap.ker (shift P) : Submodule F (Coeffs d)) = degree J := by
  have he : (LinearMap.ker (shift P)).comap (pureLinear c.val) = LinearMap.ker (drift P) := by
    ext v
    rw [Submodule.mem_comap,LinearMap.mem_ker,shift_product c.property.2,LinearMap.mem_ker]
    exact ⟨fun h => prod_inj c.property.1 (h.trans (map_zero _).symm),fun h => by rw [h,map_zero]⟩
  change meetSize (J.val.map (pureLinear c.val)) (LinearMap.ker (shift P)) = degree J
  rw [meet_map (prod_inj c.property.1),he,meetSize,inf_comm]
  rfl

end Gruppen2048.Binary.Fourth.Flat.Incidence
