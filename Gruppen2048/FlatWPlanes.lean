module
public import Gruppen2048.FlatWCert

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Planes
abbrev Plane := Six ℕ

def unit : Plane := ⟨Tab.plane 0,Tab.plane 2,Tab.plane 5,Tab.plane 1,Tab.plane 3,Tab.plane 4⟩
def atBit (u : Plane) (n : ℕ) : Six Bool :=
  ⟨u.r.testBit n,u.s.testBit n,u.t.testBit n,u.d.testBit n,u.e.testBit n,u.f.testBit n⟩
def get (u : Plane) (a : Form) := pack6 (atBit u a.val)

theorem at_unit (a : Form) : atBit unit a.val = unpack6 a := by
  simp only [atBit,unit,Tab.plane_spec,unpack6];rfl
theorem get_unit (a : Form) : get unit a = a := by rw [get,at_unit,six_right]

def gate (u : ℕ) (b : Bool) := if b then u else 0
theorem gate_bit (u n : ℕ) (b : Bool) : (gate u b).testBit n = (b && u.testBit n) := by
  cases b <;> simp [gate]

def pair (u : Plane) (a b : Bits) :=
  gate u.r (a.x && b.x) ^^^ gate u.s (a.y && b.y) ^^^ gate u.t (a.z && b.z) ^^^
  gate u.d (a.y && b.x) ^^^ gate u.e (a.z && b.x) ^^^ gate u.f (a.z && b.y)
theorem pair_bit (u : Plane) (a b : Bits) (n) :
    (pair u a b).testBit n = Bits.pair (atBit u n) a b := by
  simp only [pair,Nat.testBit_xor,gate_bit,Bits.pair,atBit]

def row (m : Columns) (u : Plane) (x : Bits) (a : AxisData) :=
  pair u x m.start ^^^ pair u m.start x ^^^ gate (pair u m.start m.start) a.high

def sq (m : Columns) (u : Plane) (x : Bits) (a : AxisData) (d : Bool) :=
  gate (row m u x a) a.turn ^^^ pair u x x ^^^ gate (pair u m.start m.start) d

def cm (m : Columns) (u : Plane) (x y : Bits) (a b : AxisData) (d : Bool) :=
  (gate (row m u x a) b.turn ^^^ pair u y x) ^^^
  (gate (row m u y b) a.turn ^^^ pair u x y) ^^^ gate (pair u m.start m.start) d

def transform (m : Columns) (u : Plane) (a b c : AxisData) (d : Six Bool) : Plane :=
  ⟨sq m u m.x a d.r,sq m u m.y b d.s,sq m u m.z c d.t,cm m u m.x m.y a b d.d,
    cm m u m.x m.z a c d.e,cm m u m.y m.z b c d.f⟩

theorem transform_bit (m : Columns) (u : Plane) (a b c : AxisData) (d : Six Bool) (n : ℕ) :
    atBit (transform m u a b c d) n = m.transform (atBit u n) a b c d := by
  have hh (n : ℕ) (t : Bool) (w : ℕ) :
      (gate w t).testBit n = (w.testBit n && t) := (gate_bit _ _ _).trans (Bool.and_comm _ _)
  simp only [atBit,transform,sq,cm,hh,Nat.testBit_xor,pair_bit,Columns.transform,
    Columns.sq,Columns.cm,row,Columns.row,Bool.and_comm]

def invert (n : ℕ) (a : Bool) : ℕ := if a then n ^^^ Tab.mask else n

def move (m : Columns) (s : Site) (b : Form) (u : Plane) : Plane :=
  let v := transform m u (axisData s.x) (axisData s.y) (axisData s.z) (sixHigh s.base)
  let a := unpack6 b
  ⟨invert v.r a.r,invert v.s a.s,invert v.t a.t,invert v.d a.d,invert v.e a.e,invert v.f a.f⟩

theorem inv_bit (x : ℕ) (a : Bool) (b : Form) :
    (invert x a).testBit b.val = (a ^^ x.testBit b.val) := by
  have hm : Tab.mask.testBit b.val = true := by
    change (2^64-1 : ℕ).testBit b.val = true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true b.isLt
  cases a <;> simp only [invert,Bool.false_eq_true,↓reduceIte,Nat.testBit_xor,hm] <;> simp

theorem get_move (m : Columns) (s : Site) (b : Form) (u : Plane) (q : Form) :
    get (move m s b u) q = change6 b (m.pull s (unpack6 (get u q))) := by
  simp only [get,change6,six_left,Columns.pull,← transform_bit]
  simp only [move,atBit,inv_bit,plus6]

theorem carry {p v : Point} {e : ProofRow} {b : Form} {t : ℕ}
    (h : Fast.check (v,b) p e t) (u : Plane) (q : Form) :
    label (v,get (move e.cols v.s b u) q) = label (p,get u q) := by
  rw [get_move]
  exact (Fast.across h).all _

end Planes
end Gruppen2048.Flat.V
