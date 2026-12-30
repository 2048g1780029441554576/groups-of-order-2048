module
public import Gruppen2048.FlatVSpinOnto

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L LastPair ThirdSingle
variable {i : Index} {p : Triple i.N}

abbrev Sign := Multiplicative F

def signOf (j : Bool) : Sign := Multiplicative.ofAdd (fi j)
def testSign (a : Sign) := decide (a.toAdd = 1)

theorem signed : ∀ a, testSign (signOf a) = a := by decide +kernel

theorem test_mul (a b : Sign) : testSign (a*b) = (testSign a ^^ testSign b) := by
  change decide (a.toAdd + b.toAdd = (1 : F)) = _
  unfold testSign
  rcases casesF a.toAdd with h|h <;> rcases casesF b.toAdd with k|k <;> rw [h,k] <;> decide +kernel

theorem sign_fit (p : Triple i.N) (a b c : Bool) : p.Fits (1 : i.N →* Sign)
    (signOf a) (signOf b) (signOf c) := by
  have hh (s : Step i.N) (v : Bool) : Stamp (1 : i.N →* Sign) (signOf v) s := by
    refine ⟨?_,fun u => by simp⟩
    change signOf v*signOf v = 1
    cases v <;> decide +kernel
  have he (u v : Sign) : (1 : Sign) = ⁅u,v⁆ := (Commute.all u v).commutator_eq.symm
  exact ⟨hh _ _,hh _ _,hh _ _,he _ _,he _ _,he _ _⟩

structure Bits where
  x : Bool
  y : Bool
  z : Bool
  deriving DecidableEq

namespace Bits
def O : Bits := ⟨false,false,false⟩
def X : Bits := ⟨true,false,false⟩
def Y : Bits := ⟨false,true,false⟩
def Z : Bits := ⟨false,false,true⟩

def add (a b : Bits) : Bits := ⟨a.x ^^ b.x,a.y ^^ b.y,a.z ^^ b.z⟩

def proj (p : Triple i.N) (a : p.M) : Bits :=
  ⟨testSign ((sign_fit p true false false).hom a),
    testSign ((sign_fit p false true false).hom a),testSign ((sign_fit p false false true).hom a)⟩

theorem pr_mul (a b : p.M) : proj p (a*b) = add (proj p a) (proj p b) := by
  simp only [proj,map_mul,test_mul,add]

theorem pr_phi {a : p.M} (h : a ∈ series p.M 1) : proj p a = O := by
  have he (c : p.M →* Sign) : c a = 1 := char_kills c h
  rw [proj,he,he,he];rfl

theorem pr_base (k : i.N) : proj p (p.inc k) = O := by
  simp only [proj,Triple.Fits.base];rfl
theorem pr_x (p : Triple i.N) : proj p p.X = X := by simp only [proj,Triple.Fits.xval,signed];rfl
theorem pr_y (p : Triple i.N) : proj p p.Y = Y := by simp only [proj,Triple.Fits.yval,signed];rfl
theorem pr_z (p : Triple i.N) : proj p p.Z = Z := by simp only [proj,Triple.Fits.zval,signed];rfl
end Bits
end Gruppen2048.Flat.V
