module
public import Gruppen2048.FlatVPolynomial
public import Gruppen2048.FlatVFactors

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

variable {i j : Index} {p : Triple i.N} {t : Triple j.N}

structure Columns where
  start : Bits
  x : Bits
  y : Bits
  z : Bits
  deriving DecidableEq

namespace Columns
def read (e : p.M ≃* t.M) : Columns :=
  ⟨Bits.proj t (e (p.inc i.Z)),Bits.proj t (e p.X),Bits.proj t (e p.Y),Bits.proj t (e p.Z)⟩

def row (m : Columns) (u : Six Bool) (x : Bits) (a : AxisData) :=
  Bits.pair u x m.start ^^ Bits.pair u m.start x ^^ (a.high && Bits.pair u m.start m.start)

def sq (m : Columns) (u : Six Bool) (x : Bits) (a : AxisData) (d : Bool) :=
  ((m.row u x a && a.turn) ^^ Bits.pair u x x) ^^ (d && Bits.pair u m.start m.start)

def cm (m : Columns) (u : Six Bool) (x y : Bits) (a b : AxisData) (d : Bool) :=
  ((m.row u x a && b.turn) ^^ Bits.pair u y x) ^^
    ((m.row u y b && a.turn) ^^ Bits.pair u x y) ^^ (d && Bits.pair u m.start m.start)

def transform (m : Columns) (u : Six Bool) (a b c : AxisData) (d : Six Bool) : Six Bool :=
  ⟨m.sq u m.x a d.r,m.sq u m.y b d.s,m.sq u m.z c d.t,m.cm u m.x m.y a b d.d,
    m.cm u m.x m.z a c d.e,m.cm u m.y m.z b c d.f⟩

def pull (m : Columns) (s : Site) (u : Six Bool) :=
  m.transform u (axisData s.x) (axisData s.y) (axisData s.z) (sixHigh s.base)

theorem read_delta {s : Site} {p : Triple s.i.N} (hp : s.Matches p)
    (e : p.M ≃* t.M) (u : Six Bool) : ((Bits.bil t u).pull e).delta =
    (read e).transform u (axisData s.x) (axisData s.y) (axisData s.z) (sixHigh (actual p)) := by
  obtain ⟨ha,hb⟩ := axis_eq p.own.one hp.1
  obtain ⟨hc,hd⟩ := axis_eq p.own.two hp.2.1
  obtain ⟨he,hf⟩ := axis_eq p.own.three hp.2.2
  simp only [Bil.delta,Bil.squareBit,Bil.crossBit,Bil.correction,Bil.liftBit,ha,hb,hc,hd,he,hf]
  rfl

theorem pull_eq (v : Point) (b : Form) (e : (v.model b).M ≃* t.M) (u : Six Bool) :
    ((Bits.bil t u).pull e).delta = (read e).pull v.s u := by
  rw [read_delta (v.fitsSite b),high_fixed];rfl

end Columns
end Gruppen2048.Flat.V
