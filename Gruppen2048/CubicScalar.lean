module

public import Gruppen2048.CubicMotion
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Skalarwertige Paarungen für die eindimensionale letzte Schicht. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d e : ℕ}

def toField : Vec 1 →ₗ[F] F := LinearMap.proj 0

theorem toField_inj : Function.Injective toField := by
  intro x y he
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  rw [hi]
  exact he

def scalarAction (B : ActionData d e 1) : Vec d →ₗ[F] Module.Dual F (Vec e) where
  toFun x := toField.comp (B x)
  map_add' x y := by
    ext z
    simp only [map_add,LinearMap.add_apply,LinearMap.comp_apply]
  map_smul' c x := by
    ext z
    simp only [map_smul,LinearMap.smul_apply,LinearMap.comp_apply,RingHom.id_apply]

theorem scalarAction_eq (B : ActionData d e 1) (S : Vec e →ₗ[F] Vec 1) (x : Vec d) :
    scalarAction B x = toField.comp S ↔ B x = S := by
  constructor
  · intro he
    exact LinearMap.ext fun w => toField_inj (LinearMap.congr_fun he w)
  · intro he
    change toField.comp (B x) = _
    rw [he]

theorem scalarAction_zero (B : ActionData d e 1) (x : Vec d) :
    scalarAction B x = 0 ↔ B x = 0 := scalarAction_eq B 0 x

def scalarPair (a : Pair d → Vec 1) : Vec d →ₗ[F] Module.Dual F (Vec d) where
  toFun x := {
    toFun := fun y => toField (bil a x y)
    map_add' := by
      intro y z
      simp only [bil,Pi.add_apply,mul_add,add_smul,Finset.sum_add_distrib,map_add]
    map_smul' := by
      intro c y
      rw [RingHom.id_apply]
      rcases scalar_cases c with rfl | rfl
      · simp [bil]
      · simp }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change toField (bil a (x+y) z) = toField (bil a x z) + toField (bil a y z)
    simp only [bil,Pi.add_apply,add_mul,add_smul,Finset.sum_add_distrib,map_add]
  map_smul' c x := by
    apply LinearMap.ext
    intro z
    change toField (bil a (c • x) z) = c • toField (bil a x z)
    rcases scalar_cases c with rfl | rfl
    · simp [bil]
    · simp

theorem translate_scalar (q : Vec d →ₗ[F] Module.Dual F (Vec d)) (a : Vec d)
    (ha : q a a = 0) :
    ∃ p : Vec d →ₗ[F] Module.Dual F (Vec d), ∀ x, p x x = q (x+a) (x+a) := by
  let l : Module.Dual F (Vec d) := q a + q.flip a
  refine ⟨q + l.smulRight l,?_⟩
  intro x
  have he : l x * l x = l x := by
    rcases scalar_cases (l x) with h | h <;> simp [h]
  change q x x + l x * l x = _
  rw [he]
  simp only [map_add,LinearMap.add_apply,ha,add_zero]
  change q x x + (q a x + q x a) = _
  abel

end Gruppen2048.Binary.Third
