module

public import Gruppen2048.QuarticFlatStable

/-! Lifting a compatible pair of linear maps and factoring additive differences through the top space. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base

open Third

variable {d e : ℕ} {a b : Base d e} {g : BasisChange d} {B : BasisChange e}

theorem lift_pair (h : ∀ x, B (quad a.S x) = quad b.S (g x)) :
    ∃ P : a.Q ≃* b.Q, Above P g ∧
      ∀ w, P (firstFactor a.S w) = firstFactor b.S (B w) := by
  obtain ⟨l,h0,hl⟩ := cross_change a.S b.S g B h
  let P : a.Q ≃* b.Q := {
    toFun x := (B x.1 + l x.2,g x.2)
    invFun y := (B.symm (y.1 - l (g.symm y.2)),g.symm y.2)
    left_inv x := by simp; rfl
    right_inv x := by simp; rfl
    map_mul' x y := by
      apply Prod.ext
      · change B (x.1+y.1+cross a.S x.2 y.2)+l (x.2+y.2) =
          B x.1+l x.2+(B y.1+l y.2)+cross b.S (g x.2) (g y.2)
        rw [map_add,map_add,add_assoc,hl]; abel
      · exact map_add g _ _ }
  refine ⟨P,fun _ => rfl,fun w => ?_⟩
  change (B w + l 0,g 0) = _
  rw [h0,map_zero,add_zero]; rfl

theorem factor_top (a : Base d e) (u : a.Q → Vec e)
    (hu : ∀ v, u (firstFactor a.S v) = 0)
    (ha : ∀ x y, a.c x = 0 → a.c y = 0 → u (x*y) = u x + u y) :
    ∃ T : Vec d →ₗ[F] Vec e, ∀ x, a.c x = 0 → u x = T x.2 := by
  obtain ⟨p,hp,he⟩ := a.proj_exists
  let f := fun v => u (0,p v)
  have hh (x : a.Q) (hx : a.c x = 0) : u x = f x.2 := by
    let y : a.Q := (0,p x.2)
    have ht : firstFactor a.S x.1 * y = x := by
      rw [tap_mul]; change (x.1+0,p x.2) = x
      rw [add_zero,he _ hx]; rfl
    have hh := ha (firstFactor a.S x.1) y (a.kills (a.first _)) (hp x.2)
    rw [ht,hu,zero_add] at hh
    exact hh
  have hf (v w) : f (v+w) = f v + f w := by
    let x : a.Q := (0,p v)
    let y : a.Q := (0,p w)
    have ht := hh (x*y) (by rw [a.mul,show a.c x = 0 from hp _,show a.c y = 0 from hp _,zero_add])
    have hv : (x*y).2 = p (v+w) := (map_add p _ _).symm
    rw [ha x y (hp v) (hp w),hv] at ht
    dsimp only [f] at ht ⊢
    rw [he _ (hp _)] at ht
    exact ht.symm
  obtain ⟨T,hT⟩ := Layers.linear_of_additive f hf
  exact ⟨T,fun x hx => (hh x hx).trans (hT _).symm⟩

end Gruppen2048.Binary.Fourth.Flat.Base
