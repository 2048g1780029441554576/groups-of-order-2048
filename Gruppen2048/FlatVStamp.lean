module
public import Gruppen2048.FlatVStack

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

variable {N G : Type} [Group N] [Group G]

structure Stamp (j : N →* G) (x : G) (s : Step N) : Prop where
  sq : x*x = j s.q
  push : ∀ a, x*j a = j (s.α a)*x

namespace Stamp

variable {j : N →* G} {x y z : G} {r s t : Step N} {d e f : N}

theorem swap (hd : j d = ⁅y,x⁆) : y*x = j d * (x*y) := by
  rw [hd,commutatorElement_def]
  group

theorem over (a : Stamp j x r) (b : Stamp j y s) (hj : Function.Injective j)
    (hd : j d = ⁅y,x⁆) : Step.Over r s d := by
  constructor
  · intro u
    apply hj
    apply mul_right_cancel (b := x*y)
    rw [map_mul,map_mul,mul_assoc,← swap hd,← mul_assoc,← b.push,mul_assoc,← a.push,
      ← mul_assoc,swap hd,mul_assoc,mul_assoc, b.push,← mul_assoc x,a.push]
    simp only [mul_assoc]
  · apply hj
    apply mul_right_cancel (b := y)
    rw [map_mul,map_mul,← b.push,← a.sq,← mul_assoc y,swap hd]
    simp only [mul_assoc]
    rw [swap hd,← mul_assoc x (j d),a.push]
    simp only [mul_assoc]
  apply hj
  apply mul_right_cancel (b := x)
  rw [map_mul,map_mul,mul_assoc,← a.push,← b.sq,mul_assoc y,swap hd]
  rw [← mul_assoc y,b.push]
  simp only [mul_assoc]
  rw [← mul_assoc y,swap hd]
  simp only [mul_assoc]

theorem diamond (a : Stamp j x r) (b : Stamp j y s) (c : Stamp j z t)
    (hj : Function.Injective j)
    (hd : j d = ⁅y,x⁆) (he : j e = ⁅z,x⁆) (hf : j f = ⁅z,y⁆) : Step.Diamond r s t d e f := by
  apply hj
  apply mul_right_cancel (b := x*(y*z))
  calc
    _ = z*y*x := by
      rw [swap hf,mul_assoc (j f),mul_assoc y,swap he,← mul_assoc y,b.push]
      simp only [mul_assoc,map_mul]
      rw [← mul_assoc y,swap hd]
      simp only [mul_assoc]
    _ = _ := by
      rw [mul_assoc z,swap hd,← mul_assoc z,c.push]
      simp only [mul_assoc,map_mul]
      rw [← mul_assoc z,swap he]
      simp only [mul_assoc]
      rw [swap hf,← mul_assoc x,a.push]
      simp only [mul_assoc]

def lift (a : Stamp j x r) := r.extend j x a.sq a.push
@[simp] theorem lift_inc (a : Stamp j x r) (u : N) : a.lift (r.inc u) = j u := by
  rw [lift,Step.extend_inc]
@[simp] theorem lift_top (a : Stamp j x r) : a.lift r.top = x := by rw [lift,Step.extend_top]

theorem grow (a : Stamp j x r) (b : Stamp j y s) (hd : j d = ⁅y,x⁆)
    (h : Step.Over r s d) : Stamp a.lift y (Step.stack h) := by
  constructor
  · change y*y = a.lift (r.inc s.q)
    rw [lift_inc,b.sq]
  intro u
  change y*a.lift u = a.lift (Step.stackAction h u)*y
  symm
  apply Step.by_parts (a.lift.comp (Step.stackAction h)) a.lift y _ _ u
  · intro k
    simp [b.push]
  simp [swap hd,mul_assoc]

end Stamp

end Gruppen2048.Flat.V
