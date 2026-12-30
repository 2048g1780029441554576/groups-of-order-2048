module
public import Gruppen2048.FlatVTransfer

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

variable {i : Index} {p : Triple i.N}

def penBit (x : Addr i) : Bool := decide ((actionImg i x).read (pen i) ≠ pen i)
def topBit (x : Addr i) : Bool := Index.half (actionImg i x).Z

theorem penBit_eq {x : p.M} {s : Step i.N} (hx : Stamp p.inc x s)
    {u : Addr i} (hu : s.α = act u) : Valid.toggle p x = penBit u := by
  classical
  unfold Valid.toggle penBit
  apply decide_eq_decide.mpr
  rw [hx.push,hu,read_act]
  exact not_congr (mul_right_cancel_iff.trans p.inj.eq_iff)

structure AxisData where
  turn : Bool
  high : Bool
  deriving DecidableEq

def axisData (u : Addr i) : AxisData := ⟨penBit u,topBit u⟩

def sixHigh (a : Six i.N) : Six Bool :=
  ⟨Index.half a.r,Index.half a.s,Index.half a.t,Index.half a.d,Index.half a.e,Index.half a.f⟩

theorem high_const (k : i.N) (a b : Form) (j : ℕ) :
    Index.half (vary k a b j) = Index.half k := by
  have he : Index.half (extra i (a.val.testBit j) (b.val.testBit j)) = false := by
    unfold extra
    split <;> first | exact (Index.hi_zero _).2.1 | exact (Index.hi_zero _).1
  have ht : Index.odd (extra i (a.val.testBit j) (b.val.testBit j)) = false := extra_phi i _ _
  rw [vary,Index.half_mul,he,ht,Bool.and_false,Bool.xor_false,Bool.xor_false]

theorem high_fixed (v : Point) (b : Form) :
    sixHigh (actual (v.model b)) = sixHigh v.s.base := by
  rw [Point.fields]
  simp only [Site.data,Six.varyAll,sixHigh,high_const]

theorem axis_eq {x : p.M} {s : Step i.N} (hx : Stamp p.inc x s)
    {u : Addr i} (hu : s.α = act u) :
    Valid.toggle p x = (axisData u).turn ∧ Index.half (s.α i.Z) = (axisData u).high :=
  ⟨penBit_eq hx hu, by rw [hu,← val_Z];rfl⟩
end Gruppen2048.Flat.V
