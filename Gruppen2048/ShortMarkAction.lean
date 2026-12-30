module
public import Gruppen2048.ShortMarkCoord

/-! Die Wirkung eines Parameters auf dem einheitlichen Koordinatenmodul. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortMark
open PC ShortNextForms
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
variable {Q A : Type} [Group Q] [AddCommGroup A] {φ : Q →* AddAut A}
  {μ ν : A →+ ZMod 2} {i : ℕ} {s : Bool} {rs : Code} {xs : List Q}

abbrev TopV := Multiplicative (V false)
def dirs : List TopV := [Multiplicative.ofAdd (xV false),Multiplicative.ofAdd (yV false),
  Multiplicative.ofAdd (zV false),1,1,1,1,1]

def chi (i k : ℕ) (u : TopV) : ZMod 2 :=
  bit (i.testBit k) (X u.toAdd) + bit (i.testBit (k+1)) (Y u.toAdd) +
    bit (i.testBit (k+2)) (Z u.toAdd)

theorem chi_one (i k : ℕ) : chi i k 1 = 0 := by
  have h (b : Bool) : bit b 0 = 0 := by cases b <;> rfl
  change bit _ 0 + bit _ 0 + bit _ 0 = _
  rw [h,h,h,add_zero,add_zero]
theorem chi_mul (i k : ℕ) (u v' : TopV) : chi i k (u*v') = chi i k u + chi i k v' := by
  have h (b : Bool) (x y : ZMod 2) : bit b (x+y) = bit b x + bit b y := by
    cases b <;> simp [bit]
  have z : Z (u*v').toAdd = Z u.toAdd + Z v'.toAdd := by
    change Z u.toAdd + Z v'.toAdd + 0 = _
    rw [add_zero]
  have x : X (u*v').toAdd = X u.toAdd + X v'.toAdd := rfl
  have y : Y (u*v').toAdd = Y u.toAdd + Y v'.toAdd := rfl
  rw [chi,x,y,z,h,h,h,chi,chi]
  abel

def shear (s : Bool) (b c : ZMod 2) : AddAut (V s) :=
  let f := fun a : V s => a + lowV s (b * X a + c * Y a)
  { toFun := f
    invFun := f
    left_inv := by
      intro a
      change a + lowV s _ + lowV s (b * (X a + 0) + c * (Y a + 0)) = _
      rw [add_zero,add_zero,add_assoc,← map_add,show ∀ x : ZMod 2, x+x=0 by decide +kernel,map_zero,add_zero]
    right_inv := by
      intro a
      change a + lowV s _ + lowV s (b * (X a + 0) + c * (Y a + 0)) = _
      rw [add_zero,add_zero,add_assoc,← map_add,show ∀ x : ZMod 2, x+x=0 by decide +kernel,map_zero,add_zero]
    map_add' := by
      intro a d
      change a + d + lowV s (b * (X a + X d) + c * (Y a + Y d)) = a + lowV s _ + (d + lowV s _)
      simp only [mul_add,map_add]
      abel }

def action (π : Q →* TopV) (s : Bool) (i : ℕ) : Q →* AddAut (V s) where
  toFun x := shear s (chi i 3 (π x)) (chi i 0 (π x))
  map_one' := by
    rw [map_one,chi_one,chi_one]
    apply AddEquiv.ext
    intro a
    change a + lowV s (0 * X a + 0 * Y a) = a
    simp
  map_mul' x y := by
    rw [map_mul,chi_mul,chi_mul]
    apply AddEquiv.ext
    intro a
    change a + lowV s ((_ + _) * X a + (_ + _) * Y a) =
      a + lowV s _ + lowV s (chi i 3 (π x) * (X a + 0) + chi i 0 (π x) * (Y a + 0))
    simp only [add_zero,add_mul,map_add]
    abel

theorem action_apply (π : Q →* TopV) (s : Bool) (i : ℕ) (x : Q) (a : V s) :
    action π s i x a = a + lowV s (chi i 3 (π x) * X a + chi i 0 (π x) * Y a) := rfl

theorem chi_dir (i : ℕ) (k : ℕ) (j : ℕ) (hj : j < 3) (a : ZMod 2) :
    chi i k (dirs.getD j 1) * a = bit (i.testBit (k+j)) a := by
  have h (b : Bool) : bit b 0 = 0 := by cases b <;> rfl
  have g (b : Bool) : bit b 1 * a = bit b a := by cases b <;> simp [bit]
  interval_cases j
  · change (bit _ 1 + bit _ 0 + bit _ 0) * a = _
    rw [h,h,add_zero,add_zero,g,Nat.add_zero]
  · change (bit _ 0 + bit _ 1 + bit _ 0) * a = _
    rw [h,h,zero_add,add_zero,g]
  · change (bit _ 0 + bit _ 0 + bit _ 1) * a = _
    rw [h,h,zero_add,zero_add,g]

#print axioms action
end Gruppen2048.Fifth.ShortMark
