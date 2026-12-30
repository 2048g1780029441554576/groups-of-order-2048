module
public import Gruppen2048.FlatVQuarter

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

def zz (q : Bil p.M) := q.B (p.inc i.Z) (p.inc i.Z)
def liftBit (q : Bil p.M) (k : i.N) := Index.half k && q.zz

include h in
theorem on_base (k : i.N) (x : p.M) :
    q.B (p.inc k) x = (Index.odd k && q.B (p.inc i.Z) x) ∧
    q.B x (p.inc k) = (Index.odd k && q.B x (p.inc i.Z)) := by
  cases ho : Index.odd k with
  | false =>
    have hk := h.one.mpr (show k ∈ i.phi from ho)
    exact ⟨q.nilL hk _,q.nilR hk _⟩
  | true =>
    have hk : p.inc k*p.inc i.Z ∈ series p.M 1 := by
      rw [← map_mul,h.one]
      change Index.odd _ = false
      rw [Index.odd_mulN,ho,Index.hz];rfl
    have hl := q.nilL hk x
    have hr := q.nilR hk x
    rw [q.left] at hl
    rw [q.right] at hr
    have aux : ∀ a b : Bool, (a ^^ b) = false → a = b := by decide +kernel
    simp only [Bool.true_and]
    exact ⟨aux _ _ hl,aux _ _ hr⟩

include h in
theorem lift_sum (a b : i.N) : q.liftBit (a*b) =
    (q.liftBit a ^^ q.liftBit b ^^ q.B (p.inc a) (p.inc b)) := by
  rw [(q.on_base h a _).1,(q.on_base h b _).2]
  simp only [liftBit,zz,Index.half_mul]
  exact (by decide +kernel : ∀ a b c d e : Bool,
    ((a ^^ b ^^ (c && d)) && e) = ((a && e) ^^ (b && e) ^^ (c && (d && e)))) _ _ _ _ _

def liftBase (q : Bil p.M) (h : Valid p) (t : Tip p.M) : i.N →* q.Spin t where
  toFun k := ⟨t.add (p.inc k) (q.liftBit k)⟩
  map_one' := by
    apply Spin.ext q t
    change t.add (p.inc 1) (q.liftBit 1) = 1
    rw [map_one,liftBit,show Index.half (1 : i.N) = false from (Index.hi_zero _).1,Bool.false_and,t.no]
  map_mul' a b := by
    apply Spin.ext q t
    change t.add (p.inc (a*b)) (q.liftBit (a*b)) =
      t.add (t.add (p.inc a) _ * t.add (p.inc b) _) (q.B (t.add _ _) (t.add _ _))
    rw [t.mul,t.twice,q.left_add,q.right_add,q.lift_sum h,map_mul]

theorem lift_val (t : Tip p.M) (k : i.N) :
    (q.liftBase h t k).val = t.add (p.inc k) (q.liftBit k) := rfl
end Bil
end Gruppen2048.Flat.V
