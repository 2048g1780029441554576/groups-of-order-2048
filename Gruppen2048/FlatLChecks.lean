module
public import Gruppen2048.FlatLRaw

@[expose] public section
namespace Gruppen2048.Flat.L

set_option maxHeartbeats 80000000
set_option Elab.async false
set_option maxRecDepth 8192


variable {i : I}

def phi (a : Fin 64) : K i := elt (a.val+32*(a.val/32))
def little (a : Fin 8) : K i := elt (2*(a.val%4)+16*(a.val/4))
def norm (i : I) (x : Fin 8) (y : Fin 64) : K i × T :=
  let n := normCode i >>> (11*(x.val*64+y.val))
  (elt n,⟨n/128%16,by omega⟩)

def lookup (x y : K i) : T :=
  let l := (x*w⁻¹).x.val
  let m := (y*z⁻¹).x.val
  (norm i ⟨(l/2%4+4*(l/16))%8,by omega⟩ ⟨(m%32+32*(m/64))%64,by omega⟩).2

def bad (i : I) (x : T) : K i × K i :=
  let n := badCode i >>> (14*x.val)
  (elt (n/128),elt n)

def B (i : I) (x : T) := (bc i).testBit (2*x.val)
def C (i : I) (x : T) := (bc i).testBit (2*x.val+1)
def bval (i : I) (x : U) := B i (rawTag i x)
def cval (i : I) (x : U) := C i (rawTag i x)

def prodTag (i : I) (x y : T) : T :=
  lookup (rawAct x (rawAct y (w : K i))) (rawAct x (rawAct y z))

def down (x : K i) : K i := elt (x.x.val - if x.x.val%8 ≠ 0 then 1 else if x.x.val%32 ≠ 0 then 8 else 32)
def front (x : K i) : Fin 3 := if x.x.val%8 ≠ 0 then 0 else if x.x.val%32 ≠ 0 then 1 else 2

def below (x : K i) := x.x.val%32+32*(x.x.val/64)
def low (x : K i) := x.x.val/2%4+4*(x.x.val/16)

def TestRaw (i : I) : Prop := ∀ t, ∀ a : K i, a = 1 ∨ rawAct t a =
      rawAct t (gen (front a)) * rawAct t (down a)
instance (i) : Decidable (TestRaw i) := by unfold TestRaw; infer_instance

def TestNorm (i : I) : Prop := ∀ x y, let n := norm i x y
    ; (little x * w = n.1 * rawAct n.2 w * n.1⁻¹) ∧ (phi y * z = n.1 * rawAct n.2 z * n.1⁻¹) ∧
      (∃ h, n.1 = phi h)
instance (i) : Decidable (TestNorm i) := by unfold TestNorm; infer_instance

def TestLook (i : I) : Prop := ∀ x, ∀ j, let h : K i := phi j
    ; lookup (h*rawAct x w*h⁻¹) (h*rawAct x z*h⁻¹) = x
instance (i) : Decidable (TestLook i) := by unfold TestLook; infer_instance

def TestGood (i : I) : Prop := ∀ x, let p := bad i x
    ; rawAct x (p.1*p.2) = rawAct x p.1 * rawAct x p.2 →
    ∀ j, let h := (phi j : K i)
    ; rawAct x h = h → rawAct x (rawAct x w) * h = h*w →
      rawAct x (rawAct x z) * h = h*z → x.val < num i
instance (i) : Decidable (TestGood i) := by unfold TestGood; infer_instance

def TestRight (i : I) : Prop := ∀ t, ∀ a : K i, ∀ k, act t (a*gen k) = act t a * act t (gen k)
instance (i) : Decidable (TestRight i) := by unfold TestRight; infer_instance

def TestCross (i : I) : Prop := ∀ (x y : U) k, x.val < dimN i → y.val < dimN i →
    act x (act y (gen k)) * corr i x y = corr i x y * act (add x y) (gen k)
instance (i) : Decidable (TestCross i) := by unfold TestCross; infer_instance

def TestLevels (i : I) : Prop := ∀ a b c : U, a.val < dimN i → b.val < dimN i → c.val < dimN i →
    corr i a b * corr i (add a b) c = act a (corr i b c) * corr i a (add b c)
instance (i) : Decidable (TestLevels i) := by unfold TestLevels; infer_instance

def TestCenter (i : I) : Prop := ∀ a : K i, (v*a = a*v) ∧ (a*w = w*a → a*z = z*a → a = 1 ∨ a = v)
instance (i) : Decidable (TestCenter i) := by unfold TestCenter; infer_instance


end Gruppen2048.Flat.L
