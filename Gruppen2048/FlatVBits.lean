module
public import Gruppen2048.FlatVSix

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Tab
variable {i : Index}

def mask := 2^64-1

def plane (d : Fin 6) : ℕ :=
  match d.val with
  | 0 => 0xaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | _ => 0xffffffff00000000

def hold (P : Prop) [Decidable P] := if P then mask else 0
def both (j : Fin 6) (p : Bool → ℕ) :=
  (plane j &&& p true) ||| ((mask ^^^ plane j) &&& p false)

theorem hold_spec (a : Form) (P : Prop) [Decidable P] :
    (hold P).testBit a.val = true ↔ P := by
  by_cases h : P
  · rw [hold,if_pos h,mask,Nat.testBit_two_pow_sub_one];simp [a.isLt,h]
  simp [hold,h]

theorem plane_spec : ∀ a : Form, ∀ j : Fin 6,
    (plane j).testBit a.val = a.val.testBit j.val := by decide +kernel

theorem both_spec (a : Form) (j : Fin 6) (p : Bool → ℕ) :
    (both j p).testBit a.val = (p (a.val.testBit j.val)).testBit a.val := by
  simp only [both,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,plane_spec,
    mask,Nat.testBit_two_pow_sub_one,decide_eq_true a.isLt]
  cases a.val.testBit j.val <;> simp

def lift1 (x : i.N) (b : Bool) := x * extra i b false

theorem lift_spec (x : i.N) (a : Form) (j : Fin 6) :
    lift1 x (a.val.testBit j.val) = vary x a 0 j.val := by simp [lift1,vary]

def hit (k : i.N → Bool) (x : i.N) (j : Fin 6) :=
  both j fun h => hold (k (lift1 x h) = true)

def hitAll (s : Site) (k : s.i.N → Bool) :=
  let v := s.base
  hit k v.r 0 ||| hit k v.s 2 ||| hit k v.t 5 |||
  hit k v.d 1 ||| hit k v.e 3 ||| hit k v.f 4 |||
  hold (k ((actionImg s.i s.x).Z*s.i.Z⁻¹) = true) |||
  hold (k ((actionImg s.i s.y).Z*s.i.Z⁻¹) = true) |||
  hold (k ((actionImg s.i s.z).Z*s.i.Z⁻¹) = true)

theorem hitAll_spec (s : Site) (k : s.i.N → Bool) (a : Form) :
    (hitAll s k).testBit a.val = true ↔ ∃ z ∈ s.rels (s.data a 0), k z = true := by
  simp only [hitAll,hit,Nat.testBit_or,Bool.or_eq_true,both_spec,hold_spec,lift_spec,
    Site.rels,Site.data,Six.varyAll]
  simp [or_assoc]

def span (s : Site) := hitAll s Index.mark &&& hitAll s Step.M.flag &&&
  hitAll s (fun k => Index.mark k ^^ k.flag)

theorem span_spec (s : Site) (a : Form) :
    (span s).testBit a.val = true ↔ Wide (s.rels (s.data a 0)) := by
  simp only [span,Nat.testBit_and,Bool.and_eq_true,hitAll_spec,Wide,and_assoc]
  have h (x y : Bool) : (x ^^ y) = true ↔ x ≠ y := by cases x <;> cases y <;> decide
  simp only [h]

end Tab
end Gruppen2048.Flat.V
