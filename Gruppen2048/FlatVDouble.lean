module
public import Gruppen2048.FlatLWord

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

/-! Normalwörter für einen Schritt vom Index zwei und ihre universelle Eigenschaft. -/
variable {N G : Type} [Group N] [Group G]

structure Step (N : Type) [Group N] where
  α : N →* N
  q : N
  fix : α q = q
  cross : ∀ a, α (α a) * q = q * a

namespace Step

structure M (e : Step N) where
  low : N
  flag : Bool

variable (e : Step N)

def turn (s : Bool) (x : N) := if s then e.α x else x
def carry (s t : Bool) := if s && t then e.q else (1 : N)

def times (x y : e.M) : e.M := ⟨x.low * e.turn x.flag y.low * e.carry x.flag y.flag,x.flag ^^ y.flag⟩
def rev (x : e.M) : e.M := ⟨(e.carry x.flag x.flag)⁻¹ * (e.turn x.flag x.low)⁻¹,x.flag⟩
def unitM : e.M := ⟨1,false⟩

instance : Group e.M where
  one := e.unitM
  mul := e.times
  inv := e.rev
  mul_assoc x y z := by
    change e.times (e.times x y) z = e.times x (e.times y z)
    obtain ⟨x,a⟩ := x
    obtain ⟨y,b⟩ := y
    obtain ⟨z,c⟩ := z
    cases a <;> cases b <;> cases c <;> simp [times,turn,carry,mul_assoc,e.fix,e.cross]
  one_mul x := by
    change e.times e.unitM x = x
    cases x; simp [times,unitM,carry,turn]
  mul_one x := by
    change e.times x e.unitM = x
    obtain ⟨x,a⟩ := x
    cases a <;> simp [times,unitM,carry,turn]
  inv_mul_cancel x := by
    change e.times (e.rev x) x = e.unitM
    cases x; simp [times,rev,unitM]

def inc : N →* e.M where
  toFun x := ⟨x,false⟩
  map_one' := rfl
  map_mul' x y := by
    change M.mk (x*y) false = M.mk (x*y*1) false
    rw [mul_one]

def top : e.M := ⟨1,true⟩
theorem inj : Function.Injective e.inc := fun _ _ he => congrArg M.low he

theorem form (a : N) (s : Bool) : e.inc a * (if s then e.top else 1) = M.mk a s := by
  cases s
  · exact mul_one _
  change M.mk (a*1*1) true = _
  rw [mul_one,mul_one]

theorem square : e.top * e.top = e.inc e.q := by
  change M.mk (1*e.α 1*e.q) false = _
  rw [map_one,one_mul,one_mul]
  rfl

theorem push (x : N) : e.top * e.inc x = e.inc (e.α x) * e.top := by
  change M.mk (1*e.α x*1) true = M.mk (e.α x*1*1) true
  rw [one_mul,mul_one,mul_one]

theorem card : Nat.card e.M = Nat.card N * 2 := by
  let k : e.M ≃ N × Bool := ⟨fun x => (x.low,x.flag),fun p => ⟨p.1,p.2⟩,
    fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr k,Nat.card_prod]
  simp [Nat.card_eq_fintype_card]

instance [Finite N] : Finite e.M := Finite.of_injective
  (fun x : e.M => (x.low,x.flag)) (by rintro ⟨_,_⟩ ⟨_,_⟩ h; simpa using h)

def extend (j : N →* G) (g : G) (hs : g*g = j e.q)
    (ht : ∀ x, g * j x = j (e.α x) * g) : e.M →* G where
  toFun x := j x.low * if x.flag then g else 1
  map_one' := by change j 1 * 1 = 1; simp
  map_mul' := by
    rintro ⟨x,a⟩ ⟨y,b⟩
    change j (x * e.turn a y * e.carry a b) * (if a ^^ b then g else 1) = _
    cases a <;> cases b <;> simp [turn,carry,mul_assoc,← hs]
    · exact (ht y).symm
    all_goals rw [← mul_assoc g,ht,mul_assoc]

@[simp] theorem extend_inc (j : N →* G) (g : G) (hs ht) (x : N) :
    e.extend j g hs ht (e.inc x) = j x := mul_one _

@[simp] theorem extend_top (j : N →* G) (g : G) (hs ht) :
    e.extend j g hs ht e.top = g := by
  change j 1 * g = g
  simp

theorem detect {f g : e.M →* G} (h : ∀ x, f (e.inc x) = g (e.inc x))
    (ht : f e.top = g e.top) : f = g := by
  ext x
  obtain ⟨a,s⟩ := x
  rw [← e.form a s,map_mul,map_mul,h]
  cases s <;> simp [ht]

theorem extend_inj (j : N →* G) (g : G) (hs ht)
    (hj : Function.Injective j) (hg : g ∉ j.range) : Function.Injective (e.extend j g hs ht) := by
  apply (injective_iff_map_eq_one _).mpr
  rintro ⟨x,a⟩
  change j x * (if a then g else 1) = 1 → _
  cases a
  · simp only [Bool.false_eq_true,ite_false,mul_one]
    intro hx
    rw [hj (hx.trans j.map_one.symm)]
    rfl
  intro hx
  exact (hg ⟨x⁻¹,by rw [map_inv];exact inv_eq_of_mul_eq_one_right hx⟩).elim

end Step

end Gruppen2048.Flat.V
