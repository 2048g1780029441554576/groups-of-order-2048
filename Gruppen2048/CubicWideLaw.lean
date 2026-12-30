module

public import Gruppen2048.CubicWideSection

/-! A natural cocycle when the cross term is a single linear factor
times a surjective linear map. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

open Layers

variable {d e h : ℕ} {S : Vec e →ₗ[F] Vec h} {C : ActionData e e h}

namespace Chart

variable (D : Chart S C)

def step (v w : Vec e) := D.u v - D.u (v+w)

theorem step_eq (v w : Vec e) :
    D.step v w = (standardLayers S).inc (C v w) - D.u w := by
  have he : D.u (v+w) = D.u v + D.u w - (standardLayers S).inc (C v w) :=
    eq_sub_of_add_eq (D.add _ _).symm
  rw [step,he]
  abel

theorem step_sub (v w z : Vec e) :
    D.step (v+w) z - D.step w z = (standardLayers S).inc (C v z) := by
  rw [step_eq,step_eq,map_add,LinearMap.add_apply,map_add]
  abel

theorem step_neg (w z : Vec e) : -D.step w z = D.step w z + (standardLayers S).inc (S z) := by
  have he : (standardLayers S).inc (S z) = D.u z + D.u z := by
    have hh := (standardLayers S).dbl (D.u z)
    rwa [D.proj] at hh
  rw [he,step_eq,neg_sub,sub_eq_add_neg,Layers.neg_inc]
  abel

theorem step_telescope (v w z : Vec e) :
    D.step v w + D.step (v+w) z = D.step v (w+z) := by
  simp only [step,add_assoc]
  abel

end Chart

namespace Shared

variable {A : Datum d e h} (R : Shared A.s) (D : Chart A.S C)

def factor (x y : Vec d) : Carrier A.S :=
  if R.l x = 1 then D.step (R.w x) (R.w y) else 0

theorem project_factor (x y : Vec d) :
    A.kernel.proj (R.factor D x y) = cross A.s x y := by
  rw [factor,R.eq]
  rcases scalar_cases (R.l x) with h0 | h1
  · rw [h0,ite_eq_right zero_ne_one,map_zero,zero_smul]
  · rw [h1,ite_eq_left rfl,one_smul,Chart.step_eq,map_sub,Layers.proj_inc,zero_sub]
    change -(standardLayers A.S).proj _ = _
    rw [D.proj,neg_eq_of_add_eq_zero_left (twice _)]

theorem factor_diagonal (x : Vec d) :
    R.factor D x x = if R.l x = 1 then D.u (R.w x) else 0 := by
  simp only [factor,Chart.step,twice,D.zero,sub_zero]

theorem law (hc : ∀ x v, C (R.w x) v = R.adjusted x v) :
    A.kernel.Law A.B (R.factor D) := by
  refine ⟨?_,?_,?_⟩
  · intro x y z
    rw [R.project_factor,R.eq]
    simp only [factor,map_add R.l,map_add R.w]
    have h2 : (1:F)+1 = 0 := by decide
    rcases scalar_cases (R.l x) with hx | hx <;>
      rcases scalar_cases (R.l y) with hy | hy <;>
        simp only [hx,hy,h2,add_zero,zero_add,ite_eq_right zero_ne_one,ite_true,
          zero_smul,one_smul,map_zero,sub_zero]
    · rw [D.step_sub,hc,adjusted_apply,hx,zero_smul,add_zero]
    · rw [← D.step_telescope,sub_self]
    · rw [← D.step_telescope,sub_add_cancel_left,D.step_neg,
        add_sub_right_comm,D.step_sub,hc,adjusted_apply,hx,one_smul,← map_add,add_assoc,twice,add_zero]
  · intro x
    rw [factor,map_zero,ite_eq_right zero_ne_one]
  · intro x
    simp [factor,Chart.step]

#print axioms law

end Shared

end Gruppen2048.Binary.Third.Wide
