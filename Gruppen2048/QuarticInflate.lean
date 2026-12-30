module

public import Gruppen2048.QuarticShear

/-! Adding an inflated cocycle changes only the quadratic error term.
The shear contribution is linear in the chosen change of section. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth

open Third Third.Layers Third.Layers.Model

variable {M : Type} [AddCommGroup M] {d e h : ℕ}
    {L : Layers M e h} {B : ActionData d e h}
    {t : Vec d → Vec d → M} {u : L.Law B t}
    {c c' : Layers.Model u → Layers.Model u → Vec 1} {a : M → Vec 1}
    {w : Cochain d 1}

structure Inflates (c c' : Layers.Model u → Layers.Model u → Vec 1) (w : Cochain d 1) : Prop where
  left : ∀ x, w 0 x = 0
  right : ∀ x, w x 0 = 0
  eq : ∀ x y, c' x y = c x y + w x.val.1 y.val.1

theorem Inflates.residual_eq (hw : Inflates c c' w) (a : M → Vec 1)
    (x y : Layers.Model u) :
    residual c' a x y = residual c a x y + w x.val.1 y.val.1 := by
  have he : sectionChange c' a = sectionChange c a := by
    funext z
    rw [sectionChange,sectionChange,hw.eq]
    change a z.val.2 - (_ + w 0 z.val.1) = _
    rw [hw.left,add_zero]
  rw [residual,residual,adjust,adjust,he,hw.eq]
  abel

theorem Inflates.mixed (hw : Inflates c c' w) (hm : Mixed c a) : Mixed c' a := by
  constructor
  · exact hm.zero
  · intro m n
    rw [hw.residual_eq,hm.kernel,zero_add]
    exact hw.left _
  · intro v m
    rw [hw.residual_eq,hm.action,zero_add]
    exact hw.right _

theorem Inflates.error (hw : Inflates c c' w) (hm : Mixed c a)
    (hc : Central c) (hc' : Central c') {p : Coeffs d} (hp : ∀ x, diag p x = w x x) :
    errorColumns c' a = errorColumns c a + p := by
  apply diag_injective
  funext x
  rw [(hw.mixed hm).error_diag hc',diag_add,hm.error_diag hc,hp,
    reduced,reduced,hw.residual_eq]
  rfl

variable (T : Vec h →ₗ[F] Vec 1) (C : ActionData d h 1)

def shearColumns (l : Vec d →ₗ[F] Vec h) : Coeffs d :=
  columns (fun x => T (l x) + C x (l x))

theorem shear_diag (l : Vec d →ₗ[F] Vec h) (x : Vec d) :
    diag (shearColumns T C l) x = T (l x) + C x (l x) := by
  let w := fun x => T (l x) + C x (l x)
  have he (v z : Vec d) : pol w v z = C v (l z) + C z (l v) := by
    simp only [w,pol,map_add,LinearMap.add_apply]
    abel
  have hp (v z b : Vec d) : pol w (v+z) b = pol w v b + pol w z b := by
    rw [he,he,he,map_add,LinearMap.add_apply,map_add,map_add]
    abel
  exact congrFun (reconstruct w (by simp [w]) hp) x

def shearMap : (Vec d →ₗ[F] Vec h) →ₗ[F] Coeffs d where
  toFun := shearColumns T C
  map_add' l m := by
    apply diag_injective
    funext x
    simp only [diag_add,shear_diag,LinearMap.add_apply,map_add]
    abel
  map_smul' c l := by
    rcases scalar_cases c with rfl | rfl
    · simp only [zero_smul,RingHom.id_apply]
      apply diag_injective
      funext x
      simp only [shear_diag,LinearMap.zero_apply,map_zero,zero_add,diag_zero]
    · simp

theorem shearMap_diag (l : Vec d →ₗ[F] Vec h) (x : Vec d) :
    diag (shearMap T C l) x = T (l x) + C x (l x) := shear_diag T C l x

end Gruppen2048.Binary.Fourth
