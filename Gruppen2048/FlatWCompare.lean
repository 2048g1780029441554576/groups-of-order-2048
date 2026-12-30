module
public import Gruppen2048.FlatWTile

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Planes
def diff (p u : Plane) :=
  (horiz p.r ^^^ vert u.r) ||| (horiz p.s ^^^ vert u.s) ||| (horiz p.t ^^^ vert u.t) |||
  (horiz p.d ^^^ vert u.d) ||| (horiz p.e ^^^ vert u.e) ||| (horiz p.f ^^^ vert u.f)

theorem diff_bit (p u : Plane) (j q : Form) :
    (diff p u).testBit (65*j.val+q.val) = false ↔ atBit p q.val = atBit u j.val := by
  have hx : ∀ a b : Bool, (a ^^ b) = false ↔ a=b := by decide +kernel
  simp only [diff,Nat.testBit_or,Nat.testBit_xor,horiz_bit,vert_bit,
    Bool.or_eq_false_iff,hx,atBit,Six.mk.injEq,and_assoc]

def matchesAll (u p v : Plane) := (diff u unit ||| diff p v) = diff u unit
instance (u p v : Plane) : Decidable (matchesAll u p v) := by unfold matchesAll;infer_instance

theorem matchesAll.get_eq {u p v : Plane} (h : matchesAll u p v) (q : Form) :
    get v (get u q) = get p q := by
  let j := get u q
  have h0 : (diff u unit).testBit (65*j.val+q.val) = false := by
    rw [diff_bit,at_unit]
    exact (six_left _).symm
  have h1 := congrArg (fun x : ℕ => x.testBit (65*j.val+q.val)) h
  rw [Nat.testBit_or,h0,Bool.false_or,diff_bit] at h1
  exact congrArg pack6 h1.symm

#print axioms matchesAll.get_eq
end Planes
end Gruppen2048.Flat.V
