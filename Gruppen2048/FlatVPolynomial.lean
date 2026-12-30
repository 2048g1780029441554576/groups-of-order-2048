module
public import Gruppen2048.FlatVDelta
public import Gruppen2048.FlatVCharacters

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

variable {i : Index} {p : Triple i.N}

namespace Bits

def pair (u : Six Bool) (a b : Bits) :=
  (a.x && b.x && u.r) ^^ (a.y && b.y && u.s) ^^ (a.z && b.z && u.t) ^^
  (a.y && b.x && u.d) ^^ (a.z && b.x && u.e) ^^ (a.z && b.y && u.f)

theorem first (u : Six Bool) (a b c : Bits) :
    pair u (add a b) c = (pair u a c ^^ pair u b c) := by
  have hh : ∀ a b c d : Bool, ((a ^^ b) && c && d) = ((a && c && d) ^^ (b && c && d)) :=
    by decide +kernel
  simp only [pair,add,hh]
  have shuffle : ∀ a b c : Bool, (a ^^ (b ^^ c)) = (b ^^ (a ^^ c)) := by decide +kernel
  simp only [Bool.xor_assoc,Bool.xor_comm,shuffle]

theorem second (u : Six Bool) (a b c : Bits) :
    pair u a (add b c) = (pair u a b ^^ pair u a c) := by
  have hh : ∀ a b c d : Bool, (a && (b ^^ c) && d) = ((a && b && d) ^^ (a && c && d)) :=
    by decide +kernel
  simp only [pair,add,hh]
  have shuffle : ∀ a b c : Bool, (a ^^ (b ^^ c)) = (b ^^ (a ^^ c)) := by decide +kernel
  simp only [Bool.xor_assoc,Bool.xor_comm,shuffle]

theorem zero_l (u : Six Bool) (a : Bits) : pair u O a = false := by simp [pair,O]
theorem zero_r (u : Six Bool) (a : Bits) : pair u a O = false := by simp [pair,O]

def bil (p : Triple i.N) (u : Six Bool) : Bil p.M where
  B x y := pair u (proj p x) (proj p y)
  left x y z := by rw [pr_mul,first]
  right x y z := by rw [pr_mul,second]
  nilL h y := by rw [pr_phi h,zero_l]
  nilR h y := by rw [pr_phi h,zero_r]

theorem clear (u : Six Bool) (x : p.M) (s : Step i.N) :
    (bil p u).correction x s = false := by
  simp only [Bil.correction,Bil.liftBit,Bil.zz,bil,pr_base,zero_r,zero_l,Bool.and_false,Bool.xor_false]

theorem pure_delta (p : Triple i.N) (u : Six Bool) : (bil p u).delta = u := by
  simp only [Bil.delta,Bil.squareBit,Bil.crossBit,clear,Bool.false_and,Bool.false_xor]
  simp only [Bil.liftBit,Bil.zz,bil,pr_base,zero_l,pr_x,pr_y,pr_z,Bool.and_false,Bool.xor_false]
  simp [pair,X,Y,Z]

end Bits
end Gruppen2048.Flat.V
