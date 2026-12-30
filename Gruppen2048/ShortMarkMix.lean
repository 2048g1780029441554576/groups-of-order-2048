module
public import Gruppen2048.ShortMarkFlags
public import Gruppen2048.ShortMarkAut

/-! Bilder zweier Erzeuger bei festgelegter letzter Gerade. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortMark
open PC ShortNextForms
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
variable {s : Bool}
abbrev XY (s : Bool) := V s × V s
def mix (b : XY s) (a : V s) := partV b.1 (X a) + partV b.2 (Y a) + lowV s (Z a)
def pic (β : AddAut (V s)) : XY s := (β (xV s),β (yV s))
def baseXY (s : Bool) : XY s := (xV s,yV s)
theorem mix_base (a : V s) : mix (baseXY s) a = a := by
  revert a; cases s <;> decide +kernel

theorem mix_pic {β : AddAut (V s)} (h : β (zV s) = zV s) (a : V s) : mix (pic β) a = β a := by
  have he (t : ZMod 2) : β (lowV s t) = lowV s t := by
    rcases bin t with rfl | rfl
    · simp
    · exact h
  have hp (x : V s) (t : ZMod 2) : β (partV x t) = partV (β x) t := by
    unfold partV; split <;> simp
  calc
    _ = β (mix (baseXY s) a) := by simp only [mix,pic,baseXY,map_add,he,hp]
    _ = β a := by rw [mix_base]

theorem fixed_inv {β : AddAut (V s)} (h : β (zV s) = zV s) : β.symm (zV s) = zV s :=
  β.symm_apply_eq.mpr h.symm

def bAut (b d : XY s) (ha : ∀ a c, mix b (a+c) = mix b a + mix b c)
    (hi : ∀ a, mix d (mix b a) = a) (hj : ∀ a, mix b (mix d a) = a) : AddAut (V s) :=
  { toFun := mix b, invFun := mix d, left_inv := hi, right_inv := hj, map_add' := ha }

def FixLine (s : Bool) : Subgroup (AddAut (V s)) where
  carrier := {g | g (zV s) = zV s}
  one_mem' := rfl
  mul_mem' := by
    intro g h hg hh
    change g (h (zV s)) = _
    rw [show h (zV s) = zV s from hh]
    exact hg
  inv_mem' := fun {_} h => fixed_inv h

def validXY (b : XY s) : Prop :=
  b.1+b.1 = lowV s (bit s 1) ∧ b.2+b.2 = 0 ∧
  b.1 ≠ 0 ∧ b.2 ≠ 0 ∧ b.1 ≠ zV s ∧ b.2 ≠ zV s ∧ b.1 ≠ b.2 ∧ b.1 ≠ b.2+zV s
instance (b : XY s) : Decidable (validXY b) := by unfold validXY; infer_instance

theorem pic_valid (β : AddAut (V s)) (h : β (zV s) = zV s) : validXY (pic β) := by
  have H : validXY (baseXY s) := by cases s <;> decide +kernel
  obtain ⟨a,b,c,d,e,f,g,i⟩ := H
  have h0 := map_zero β
  have ht : β (lowV s (bit s 1)) = lowV s (bit s 1) := by
    cases s
    · exact h0
    · exact h
  refine ⟨(map_add β _ _).symm.trans ((congrArg β a).trans ht),
    (map_add β _ _).symm.trans ((congrArg β b).trans h0),?_,?_,?_,?_,?_,?_⟩
  · exact fun he => c (β.injective (he.trans h0.symm))
  · exact fun he => d (β.injective (he.trans h0.symm))
  · exact fun he => e (β.injective (he.trans h.symm))
  · exact fun he => f (β.injective (he.trans h.symm))
  · exact fun he => g (β.injective he)
  · intro he
    apply i
    apply β.injective
    rw [map_add,h]
    exact he

#print axioms pic_valid
end Gruppen2048.Fifth.ShortMark
