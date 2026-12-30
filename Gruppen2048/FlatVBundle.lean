module
public import Gruppen2048.FlatVTilt
public import Gruppen2048.FlatVPairing

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L
variable {i : Index} {p : Triple i.N}

namespace Bil
variable (q : Bil p.M) (h : Valid p)

def bundle (q : Bil p.M) (h : Valid p) (x : p.M) (a e : Bool) : q.Spin h.tip :=
  ⟨h.tip.add (tilt p x a) e⟩

theorem combine (x y : p.M) (a b e f) :
    q.bundle h x a e * q.bundle h y b f = q.bundle h (x*y) (a ^^ b)
      ((b && Valid.toggle p x) ^^ (e ^^ f) ^^ q.B x y) := by
  apply Spin.ext q h.tip
  rw [times]
  simp only [bundle,Tip.mul,q.left_add,q.right_add,q.tilt_left h,q.tilt_right h,h.tilt_mul,Tip.twice]

theorem lift_base (a : i.N) : q.liftBase h h.tip a =
    q.bundle h (p.inc a) false (q.liftBit a) := rfl

theorem lift_last (a : i.N) (b : Bool) : q.liftBase h h.tip (last a b) =
    q.bundle h (p.inc a) false (q.liftBit a ^^ b) := by
  apply Spin.ext q h.tip
  have hw : q.liftBit (last a b) = q.liftBit a := by
    have hu : q.liftBit i.W = false := by
      rw [liftBit,show Index.half i.W = false from (Index.hi_zero _).2.1,Bool.false_and]
    cases b
    · rfl
    change q.liftBit (a*i.W) = _
    rw [q.lift_sum h,hu,q.nilR (show p.inc i.W ∈ series p.M 1 from h.tip.mem),Bool.xor_false,Bool.xor_false]
  rw [lift_val,hw]
  change _ = h.tip.add (p.inc a) _
  have hx : p.inc (last a b) = h.tip.add (p.inc a) b := by
    cases b <;> simp [last,Valid.tip]
  rw [hx,Tip.twice,Bool.xor_comm]

def correction (q : Bil p.M) (x : p.M) (s : Step i.N) :=
  q.B x (p.inc i.Z) ^^ q.B (p.inc i.Z) x ^^ q.liftBit (s.α i.Z)

def move (q : Bil p.M) (h : Valid p) (x : p.M) (s : Step i.N) :=
  q.bundle h x (q.correction x s) false

noncomputable def squareBit (q : Bil p.M) (x : p.M) (s : Step i.N) :=
  ((q.correction x s && Valid.toggle p x) ^^ q.B x x) ^^ q.liftBit s.q

noncomputable def crossBit (q : Bil p.M) (x y : p.M) (r s : Step i.N) (d : i.N) :=
  ((q.correction x r && Valid.toggle p y) ^^ q.B y x) ^^
    ((q.correction y s && Valid.toggle p x) ^^ q.B x y) ^^ q.liftBit d

theorem square {x : p.M} {s : Step i.N} (hx : Stamp p.inc x s) :
    q.move h x s * q.move h x s = q.liftBase h h.tip (last s.q (q.squareBit x s)) := by
  rw [move,combine,hx.sq,Bool.xor_self,Bool.xor_self,Bool.xor_false,lift_last,squareBit]
  congr 1
  exact (by decide +kernel : ∀ a b : Bool, a = (b ^^ (a ^^ b))) _ _

theorem cross {x y : p.M} {d : i.N} (hd : p.inc d = ⁅y,x⁆) (r s : Step i.N) :
    q.liftBase h h.tip (last d (q.crossBit x y r s d)) = ⁅q.move h y s,q.move h x r⁆ := by
  suffices hh : q.move h y s*q.move h x r = q.liftBase h h.tip (last d (q.crossBit x y r s d)) *
      (q.move h x r*q.move h y s) by
    rw [commutatorElement_def,hh];group
  have hp : p.inc d ∈ series p.M 1 := by rw [hd];exact comm_mem _ _
  have he : p.inc d*(x*y) = y*x := by rw [hd,commutatorElement_def];group
  simp only [move,combine,lift_last,h.toggle_phi hp,q.nilL hp,Bool.false_xor,
    Bool.xor_false,Bool.and_false,he,crossBit]
  rw [Bool.xor_comm (q.correction y s) (q.correction x r)]
  congr 1
  exact (by decide +kernel : ∀ a b c : Bool, a = ((c ^^ (a ^^ b ^^ c)) ^^ b)) _ _ _

end Bil
end Gruppen2048.Flat.V
