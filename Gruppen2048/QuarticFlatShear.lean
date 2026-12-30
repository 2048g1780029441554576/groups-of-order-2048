module

public import Gruppen2048.QuarticFlatBoundary
public import Gruppen2048.QuarticFlatMove
public import Gruppen2048.CubicTensorLaw

/-! All lifts of a prescribed map on the top differ by a unique linear shear. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base

open Third

variable {d e : ℕ} {a b : Base d e} {g : BasisChange d}

def shear (a : Base d e) (T : Vec d →ₗ[F] Vec e) : a.Q ≃* a.Q where
  toFun x := (x.1 + T x.2,x.2)
  invFun x := (x.1 - T x.2,x.2)
  left_inv x := by simp; rfl
  right_inv x := by simp; rfl
  map_mul' x y := by
    change (x.1+y.1+cross a.S x.2 y.2+T (x.2+y.2),x.2+y.2) =
      (x.1+T x.2+(y.1+T y.2)+cross a.S x.2 y.2,x.2+y.2)
    rw [map_add]
    exact Prod.ext (by dsimp only; abel) rfl

theorem shear_tap (a : Base d e) (T : Vec d →ₗ[F] Vec e) (v) :
    a.shear T (firstFactor a.S v) = firstFactor a.S v := by
  change (v + T 0,(0 : Vec d)) = _
  rw [map_zero,add_zero]; rfl

theorem shear_mul (a : Base d e) (T : Vec d →ₗ[F] Vec e) (x : a.Q) :
    a.shear T x = x * firstFactor a.S (T x.2) := by
  rw [central (a.first _),tap_mul,add_comm]
  rfl

theorem tap_map {P : a.Q ≃* b.Q} (hp : Above P g) :
    ∃ B : BasisChange e, (∀ v, P (firstFactor a.S v) = firstFactor b.S (B v)) ∧
      ∀ x, B (quad a.S x) = quad b.S (g x) := by
  let f := fun v => (P (firstFactor a.S v)).1
  have he (v) : P (firstFactor a.S v) = firstFactor b.S (f v) :=
    Prod.ext rfl ((hp _).trans (map_zero g))
  have ha (v w) : f (v+w) = f v + f w := by
    unfold f
    rw [tap_add,map_mul,he,he,← b.tap_add]
    rfl
  have hi (v) (hv : f v = 0) : v = 0 := by
    have hh := he v
    rw [hv,show firstFactor b.S 0 = 1 from rfl,← map_one P] at hh
    exact congrArg Prod.fst (P.injective hh)
  obtain ⟨B,hB⟩ := Point.linear_change f ha hi
  refine ⟨B,fun v => by rw [hB,he],fun x => ?_⟩
  let y : a.Q := (0,x)
  have hh := map_pow P y 2
  rw [twist_square,twist_square,he,hp] at hh
  rw [hB]
  exact congrArg Prod.fst hh

theorem is_shear {P : a.Q ≃* a.Q} (hp : Above P 1) : ∃ T, P = a.shear T := by
  obtain ⟨B,hB,he⟩ := tap_map hp
  have h0 : B.toLinearMap = LinearMap.id := tensor_quad_ext a.S he
  have hh (v) : P (firstFactor a.S v) = firstFactor a.S v := by
    rw [hB,show B v = v from LinearMap.congr_fun h0 v]
  let f := fun v => (P (0,v)).1
  have hv (x : a.Q) : (P x).1 = x.1 + f x.2 := by
    let y : a.Q := (0,x.2)
    have ht : firstFactor a.S x.1 * y = x := by rw [tap_mul]; simp [y]; rfl
    have hu := congrArg P ht
    rw [map_mul,hh,tap_mul] at hu
    exact congrArg Prod.fst hu.symm
  have ha (v w) : f (v+w) = f v + f w := by
    let x : a.Q := (0,v)
    let y : a.Q := (0,w)
    have hu := hv (x*y)
    rw [map_mul] at hu
    change f v + f w + cross a.S (P x).2 (P y).2 = 0+0+cross a.S v w + f (v+w) at hu
    rw [hp,hp,zero_add,zero_add,add_comm (cross a.S v w)] at hu
    exact (add_right_cancel hu).symm
  obtain ⟨T,hT⟩ := Layers.linear_of_additive f ha
  exact ⟨T,MulEquiv.ext fun x => Prod.ext ((hv x).trans (congrArg (x.1 + ·) (hT x.2).symm)) (hp x)⟩

theorem lifts {P Q : a.Q ≃* b.Q} (hp : Above P g) (hq : Above Q g) :
    ∃ T, Q = (a.shear T).trans P := by
  have h : Above (Q.trans P.symm) 1 := by
    intro x
    apply g.injective
    change g (P.symm (Q x)).2 = g x.2
    rw [← hp,P.apply_symm_apply,hq]
  obtain ⟨T,hT⟩ := is_shear h
  exact ⟨T,by rw [← hT]; exact MulEquiv.ext fun x => (P.apply_symm_apply (Q x)).symm⟩

end Gruppen2048.Binary.Fourth.Flat.Base
