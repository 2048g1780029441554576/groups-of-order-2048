module
public import Gruppen2048.FlatVCurl

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L
namespace Index
variable {i : Index} {l : I}
def high (k : K l) := k.x.val.testBit 6
def half (x : i.N) := high x.low

theorem hi_gen : ∀ l, ∀ k : K l, ∀ j,
    high (k*gen j) = (high k ^^ high (gen j : K l) ^^ (oddZ k && oddZ (gen j : K l))) := by
  decide +kernel

theorem hi_mul (x y : K l) : high (x*y) = (high x ^^ high y ^^ (oddZ x && oddZ y)) := by
  induction y using ind with
  | h =>
    have h : ∀ l, high (1 : K l) = false := by decide +kernel
    simp [h,o1]
  | step y ih j =>
    rw [← mul_assoc,hi_gen,hi_gen,ih,odd_mul,odd_mul]
    exact (by decide +kernel : ∀ a b c d e f : Bool,
      (a ^^ b ^^ (d && e) ^^ c ^^ ((d ^^ e) && f)) =
      (a ^^ (b ^^ c ^^ (e && f)) ^^ (d && (e ^^ f)))) _ _ _ _ _ _

theorem hi_zero : ∀ l, high (1 : K l) = false ∧ high (v : K l) = false ∧
    ∀ c, ∀ k : K l, high (tau c k) = high k := by decide +kernel

theorem half_mul (a b : i.N) :
    half (a*b) = (half a ^^ half b ^^ (odd a && odd b)) := by
  change high (a.low*i.step.turn a.flag b.low*i.step.carry a.flag b.flag) = _
  have hx : high (i.step.turn a.flag b.low) = high b.low := by
    unfold Step.turn;split;exact (hi_zero _).2.2 _ _;rfl
  have hy : oddZ (i.step.turn a.flag b.low) = oddZ b.low := by
    unfold Step.turn;split;exact tau_odd _ _ _;rfl
  have hk : high (i.step.carry a.flag b.flag) = false ∧ oddZ (i.step.carry a.flag b.flag) = false := by
    have hu := And.intro (hi_zero i.old).1 (o1 i.old)
    unfold Step.carry;split
    · change high (if i.eps then (v : K i.old) else 1) = _ ∧ oddZ (if i.eps then (v : K i.old) else 1) = _
      split;exact ⟨(hi_zero _).2.1,ov _⟩;exact hu
    exact hu
  rw [hi_mul,hi_mul,hx,hy,hk.1,hk.2,Bool.and_false,Bool.xor_false,Bool.xor_false]
  rfl

theorem hz (i : Index) : odd i.Z = true := (by decide +kernel : ∀ l, oddZ (z : K l) = true) _

end Index
end Gruppen2048.Flat.V
