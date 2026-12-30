module
public import Gruppen2048.ShortMarkRegion
public import Gruppen2048.ShortNextFormsAction

/-! Die beiden Moduln mit fester Basis. Beim Vierer erzeugt die Verdopplung
des ersten Basisvektors die zentrale Gerade. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortMark
open Gruppen2048.Fifth.Sym ShortNextForms
set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

def V (_ : Bool) := ZMod 2 × ZMod 2 × ZMod 2
variable {s : Bool}
instance : DecidableEq (V s) := inferInstanceAs (DecidableEq (ZMod 2 × ZMod 2 × ZMod 2))
instance : Fintype (V s) := inferInstanceAs (Fintype (ZMod 2 × ZMod 2 × ZMod 2))
def v (s : Bool) (x y z : ZMod 2) : V s := (x,y,z)
def X (a : V s) : ZMod 2 := Prod.fst a
def Y (a : V s) : ZMod 2 := Prod.fst (Prod.snd a)
def Z (a : V s) : ZMod 2 := Prod.snd (Prod.snd a)

def plus (a b : V s) := v s (X a + X b) (Y a + Y b) (Z a + Z b + bit s (X a * X b))
def negV (a : V s) := v s (X a) (Y a) (Z a + bit s (X a))
theorem associative : ∀ (t : Bool) (a b c : V t), plus (plus a b) c = plus a (plus b c) := by decide +kernel
theorem laws : ∀ (t : Bool) (a b : V t), plus a b = plus b a ∧ plus (v t 0 0 0) a = a ∧
    plus a (v t 0 0 0) = a ∧ plus (negV a) a = v t 0 0 0 := by decide +kernel

instance : Zero (V s) := ⟨v s 0 0 0⟩
instance : Add (V s) := ⟨plus⟩
instance : Neg (V s) := ⟨negV⟩
instance : AddCommGroup (V s) where
  add := plus
  zero := v s 0 0 0
  neg := negV
  add_assoc := associative s
  add_comm a b := (laws s a b).1
  zero_add a := (laws s a a).2.1
  add_zero a := (laws s a a).2.2.1
  neg_add_cancel a := (laws s a a).2.2.2
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem sizeV (s : Bool) : Nat.card (V s) = 8 := by
  change Nat.card (ZMod 2 × ZMod 2 × ZMod 2) = 8
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_prod,ZMod.card]

def fstV (s : Bool) : V s →+ ZMod 2 := ⟨⟨X,rfl⟩,fun _ _ => rfl⟩
def sndV (s : Bool) : V s →+ ZMod 2 := ⟨⟨Y,rfl⟩,fun _ _ => rfl⟩
def lowV (s : Bool) : ZMod 2 →+ V s where
  toFun x := v s 0 0 x
  map_zero' := rfl
  map_add' := by cases s <;> decide +kernel

theorem lowV_inj : Function.Injective (lowV s) := fun _ _ h => congrArg Z h
theorem lowV_ker (a : V s) : fstV s a = 0 ∧ sndV s a = 0 ↔ ∃ b, lowV s b = a := by
  revert a
  cases s <;> decide +kernel
theorem doubles (a : V s) : a+a = lowV s (bit s (X a)) := by
  revert a
  cases s <;> decide +kernel
theorem fourV : ∀ a : V s, 4 • a = 0 := by cases s <;> decide +kernel

def xV (s : Bool) := v s 1 0 0
def yV (s : Bool) := v s 0 1 0
def zV (s : Bool) := v s 0 0 1

def basisV (s : Bool) : Md (V s) where
  g := fun j => (if s then [xV s,yV s] else [zV s,xV s,yV s]).getD j 0
  md := tab1 (if s then [2,1,0] else [1,1,1])
  lt := by
    intro p
    by_cases h : p < 3
    · interval_cases p <;> cases s <;> decide +kernel
    · unfold tab1
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by cases s <;> simp <;> omega)]
      decide +kernel

#print axioms associative
#print axioms doubles
end Gruppen2048.Fifth.ShortMark
