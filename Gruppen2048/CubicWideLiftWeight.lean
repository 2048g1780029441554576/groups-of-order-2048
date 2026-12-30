module

public import Gruppen2048.CubicAllCount

/-! Extension weights for any number of output coordinates. The second
block of the linear system is tested modulo a fixed movement space. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Extension

open Gruppen2048.Binary.Third.Interval Pairing

variable {V : Type} [AddCommGroup V] [Module F V] {k h : ℕ}

def postMap (X : Vec k →ₗ[F] V) (h : ℕ) :
    (Vec h →ₗ[F] Vec k) →ₗ[F] (Vec h →ₗ[F] V) where
  toFun D := X.comp D
  map_add' D E := LinearMap.ext fun v => map_add X (D v) (E v)
  map_smul' c D := LinearMap.ext fun v => map_smul X c (D v)

theorem postMap_range (X : Vec k →ₗ[F] V) (h : ℕ) :
    LinearMap.range (postMap X h) = component (LinearMap.range X) h := by
  ext Y
  rw [mem_component_iff_forall]
  constructor
  · rintro ⟨D,rfl⟩ v
    exact ⟨D v,rfl⟩
  · intro hm
    obtain ⟨J,hJ⟩ := reframe_pseudoinverse X
    refine ⟨J.comp Y,LinearMap.ext fun v => ?_⟩
    change X (J (Y v)) = Y v
    obtain ⟨w,hw⟩ := hm v
    rw [← hw,hJ]

variable (M : Submodule F (Vec h →ₗ[F] V))

noncomputable def weight (W : Submodule F V) :=
  2 ^ (Module.finrank F (Vec h →ₗ[F] V) -
    Module.finrank F ↥(M ⊔ component W h : Submodule F (Vec h →ₗ[F] V)))

noncomputable def scale :=
  2 ^ (Module.finrank F (Vec h →ₗ[F] V) - Module.finrank F M)

noncomputable def blockMap (f : V →ₗ[F] V) (A : First k) (D : Vec h →ₗ[F] Vec k) :
    (Vec k →ₗ[F] V) →ₗ[F] ((Vec k →ₗ[F] V) × (Vec h →ₗ[F] V)) where
  toFun X := (f.comp X - X.comp A.toLinearMap,X.comp D)
  map_add' X Y := by
    refine Prod.ext (LinearMap.ext fun v => ?_) (LinearMap.ext fun v => rfl)
    change f (X v + Y v) - (X (A v) + Y (A v)) =
      (f (X v) - X (A v)) + (f (Y v) - Y (A v))
    rw [map_add,add_sub_add_comm]
  map_smul' c X := by
    refine Prod.ext (LinearMap.ext fun v => ?_) (LinearMap.ext fun v => rfl)
    change f (c • X v) - c • X (A v) = c • (f (X v) - X (A v))
    rw [map_smul,smul_sub]

def freeBlock (k : ℕ) := (⊥ : Submodule F (Vec k →ₗ[F] V)).prod M

noncomputable def solution (f : V →ₗ[F] V) (A : First k) (D : Vec h →ₗ[F] Vec k) :=
  (freeBlock M k).comap (blockMap f A D)

theorem mem_solution (f : V →ₗ[F] V) (A : First k) (D : Vec h →ₗ[F] Vec k)
    (X : Vec k →ₗ[F] V) :
    X ∈ solution M f A D ↔ X ∈ homs f A ∧ X.comp D ∈ M := by
  change (f.comp X - X.comp A.toLinearMap ∈ (⊥ : Submodule F (Vec k →ₗ[F] V)) ∧ _) ↔ _
  rw [Submodule.mem_bot,sub_eq_zero,mem_homs]
  exact and_congr_left' ⟨fun h v => LinearMap.congr_fun h v,fun h => LinearMap.ext h⟩

noncomputable def system (f : V →ₗ[F] V) (A : First k) (D : Vec h →ₗ[F] Vec k) :=
  freeBlock M k ⊔ LinearMap.range (blockMap f A D)

noncomputable def value (f : V →ₗ[F] V) (A : First k) (D : Vec h →ₗ[F] Vec k) : ℕ :=
  2 ^ ((k+h)*Module.finrank F V - Module.finrank F (system M f A D))

variable [Module.Finite F V]

theorem postMap_count (X : Vec k →ₗ[F] V) :
    Nat.card (M.comap (postMap X h)) * scale M =
      2^(h*k) * weight M (LinearMap.range X) := by
  have : Module.Finite F (Vec h →ₗ[F] V) := lift_finite_hom
  have he := comap_dim (postMap X h) M
  rw [postMap_range,Module.finrank_linearMap,finrank_vec_frames,finrank_vec_frames] at he
  have hm := Submodule.finrank_le M
  have hw := Submodule.finrank_le (M ⊔ component (LinearMap.range X) h)
  rw [Module.natCard_eq_pow_finrank (K := F),show Nat.card F = 2 by
    rw [Nat.card_eq_fintype_card]; exact ZMod.card 2,scale,weight,← pow_add,← pow_add]
  congr 1
  omega

theorem solution_count (f : V →ₗ[F] V) (A : First k) (D : Vec h →ₗ[F] Vec k) :
    Nat.card (solution M f A D) * scale M = value M f A D := by
  have : Module.Finite F (Vec h →ₗ[F] V) := lift_finite_hom
  have : Module.Finite F (Vec k →ₗ[F] V) := lift_finite_hom
  have he := comap_dim (blockMap f A D) (freeBlock M k)
  rw [← solution,← system,Module.finrank_linearMap,finrank_vec_frames,
    freeBlock,prod_dim,finrank_bot,zero_add] at he
  have hm := Submodule.finrank_le M
  rw [Module.natCard_eq_pow_finrank (K := F),show Nat.card F = 2 by
    rw [Nat.card_eq_fintype_card]; exact ZMod.card 2,scale,value,← pow_add,add_mul]
  rw [Module.finrank_linearMap,finrank_vec_frames] at hm ⊢
  congr 1
  omega

#print axioms postMap_count
#print axioms solution_count

end Gruppen2048.Binary.Third.Wide.Extension
