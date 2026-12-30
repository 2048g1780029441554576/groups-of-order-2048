module
public import Gruppen2048.FlatVTip
public import Gruppen2048.FlatVQuarter

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L
variable {i : Index} {p : Triple i.N}

def tilt (p : Triple i.N) (x : p.M) (b : Bool) := if b then p.inc (pen i)*x else x

namespace Valid
variable (h : Valid p)
include h

theorem toggle_inc (k : i.N) : toggle p (p.inc k) = Index.odd k := by
  have he : p.inc k*p.inc (pen i) = h.tip.add (p.inc (pen i)*p.inc k) (Index.odd k) := by
    rw [← map_mul,pen_push,← map_mul]
    cases Index.odd k <;> simp [last,tip]
  rw [toggle,he]
  have hw : h.tip.w ≠ 1 := h.tip_mem.2
  cases Index.odd k <;> simp [hw]

theorem toggle_phi {x : p.M} (hx : x ∈ series p.M 1) : toggle p x = false := by
  rw [h.first_eq] at hx
  obtain ⟨k,hk,rfl⟩ := hx
  exact (h.toggle_inc k).trans hk

theorem tilt_mul (x y : p.M) (a b : Bool) :
    tilt p x a * tilt p y b = h.tip.add (tilt p (x*y) (a ^^ b)) (b && toggle p x) := by
  have h₁ (x y : p.M) (a : Bool) : h.tip.add x a * y = h.tip.add (x*y) a := by
    simpa using h.tip.mul x y a false
  have h₂ (x y : p.M) (a : Bool) : x * h.tip.add y a = h.tip.add (x*y) a := by
    simpa using h.tip.mul x y false a
  cases a <;> cases b <;> simp only [tilt,Bool.false_eq_true,↓reduceIte,Bool.false_and,
    Bool.true_and,Bool.false_xor,Bool.true_xor,Bool.not_false,Bool.not_true,Tip.no]
  · rw [← mul_assoc,h.pen_law,h₁,mul_assoc]
  · rw [mul_assoc]
  rw [mul_assoc,← mul_assoc x,h.pen_law,h₁,h₂,← mul_assoc,← mul_assoc,h.pen_sq,one_mul]

theorem tilt_base (x : p.M) (a : Bool) : ∃ k ∈ series p.M 1, tilt p x a = k*x := by
  cases a
  · exact ⟨1,one_mem _,(one_mul _).symm⟩
  exact ⟨_,series_antitone (by decide : 1 ≤ 4) h.pen_mem,rfl⟩

end Valid

namespace Bil
variable (q : Bil p.M) (h : Valid p)
include h

theorem tilt_left (x y : p.M) (b) : q.B (tilt p x b) y = q.B x y := by
  obtain ⟨k,hk,he⟩ := h.tilt_base x b
  rw [he,q.left,q.nilL hk,Bool.false_xor]

theorem tilt_right (x y : p.M) (b) : q.B x (tilt p y b) = q.B x y := by
  obtain ⟨k,hk,he⟩ := h.tilt_base y b
  rw [he,q.right,q.nilR hk,Bool.false_xor]

end Bil
end Gruppen2048.Flat.V
