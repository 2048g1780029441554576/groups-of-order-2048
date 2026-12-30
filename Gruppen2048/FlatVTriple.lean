module
public import Gruppen2048.FlatVStamp

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

variable {N G : Type} [Group N] [Group G]

structure Triple (N : Type) [Group N] where
  r : Step N
  s : Step N
  t : Step N
  d : N
  e : N
  f : N
  rs : Step.Over r s d
  rt : Step.Over r t e
  st : Step.Over s t f
  diamond : Step.Diamond r s t d e f

namespace Triple
variable (p : Triple N)

abbrev second := Step.stack p.rs
abbrev third := Step.stack (Step.parallel p.rs p.rt p.st p.diamond)
abbrev M := p.third.M

def inc : N →* p.M := p.third.inc.comp (p.second.inc.comp p.r.inc)
def X : p.M := p.third.inc (p.second.inc p.r.top)
def Y : p.M := p.third.inc p.second.top
def Z : p.M := p.third.top

theorem inj : Function.Injective p.inc :=
  p.third.inj.comp (p.second.inj.comp p.r.inj)

theorem card : Nat.card p.M = Nat.card N * 8 := by
  rw [M,Step.card,Step.card,Step.card]; ring

structure Fits (j : N →* G) (x y z : G) : Prop where
  one : Stamp j x p.r
  two : Stamp j y p.s
  three : Stamp j z p.t
  a : j p.d = ⁅y,x⁆
  b : j p.e = ⁅z,x⁆
  c : j p.f = ⁅z,y⁆

variable {p} {j : N →* G} {x y z : G}

namespace Fits
variable (h : p.Fits j x y z)

def hom : p.M →* G :=
  ((h.one.grow h.two h.a p.rs).grow (h.one.grow h.three h.b p.rt)
    (show h.one.lift (p.r.inc p.f) = ⁅z,y⁆ by rw [Stamp.lift_inc,h.c])
    (Step.parallel p.rs p.rt p.st p.diamond)).lift

@[simp] theorem base (u : N) : h.hom (p.inc u) = j u := by
  simp only [hom,inc,MonoidHom.comp_apply,Stamp.lift_inc]

@[simp] theorem xval : h.hom p.X = x := by
  simp only [hom,X,Stamp.lift_inc,Stamp.lift_top]

@[simp] theorem yval : h.hom p.Y = y := by
  simp only [hom,Y,Stamp.lift_inc,Stamp.lift_top]

@[simp] theorem zval : h.hom p.Z = z := by
  simp only [hom,Z,Stamp.lift_top]

end Fits

theorem all (p : Triple N) (v : p.M) : ∃ (a : N) (l m n : Bool),
    v = p.inc a * (if l then p.X else 1) * (if m then p.Y else 1) * (if n then p.Z else 1) := by
  obtain ⟨⟨⟨a,l⟩,m⟩,n⟩ := v
  refine ⟨a,l,m,n,?_⟩
  rw [← p.third.form,← p.second.form,← p.r.form,map_mul,map_mul,map_mul]
  simp only [apply_ite (⇑p.second.inc),apply_ite (⇑p.third.inc),map_one]
  rfl

theorem own (p : Triple N) : p.Fits p.inc p.X p.Y p.Z := by
  have hc {E : Type} [Group E] (s : Step E) : Stamp s.inc s.top s := ⟨s.square,s.push⟩
  have hc' {H : Type} [Group H] {E : Type} [Group E] {a : N →* H}
      {g : H} {r : Step N} (u : Stamp a g r) (v : H →* E) :
      Stamp (v.comp a) (v g) r :=
    ⟨by rw [← map_mul,u.sq];rfl,fun x => by rw [MonoidHom.comp_apply,← map_mul,u.push,map_mul];rfl⟩
  have hbr {H : Type} [Group H] {a b k : H} (he : a*b = k*(b*a)) : k = ⁅a,b⁆ := by
    rw [commutatorElement_def,he];group
  constructor
  · exact hc' (hc' (hc p.r) p.second.inc) p.third.inc
  · apply hc' (v := p.third.inc)
    exact ⟨p.second.square,fun x => by
      change p.second.top * p.second.inc (p.r.inc x) = p.second.inc (p.r.inc (p.s.α x))*p.second.top
      rw [Step.push];simp [second,Step.stack]⟩
  · refine ⟨p.third.square,fun x => ?_⟩
    change p.third.top * p.third.inc (p.second.inc (p.r.inc x)) = _
    rw [Step.push]
    have h : p.third.α (p.second.inc (p.r.inc x)) = p.second.inc (p.r.inc (p.t.α x)) :=
      (Step.stack_inc (Step.parallel p.rs p.rt p.st p.diamond) _).trans
        (congrArg p.second.inc (Step.stack_inc p.rt x))
    rw [h];rfl
  · apply hbr
    simp only [inc,X,Y,MonoidHom.comp_apply,← map_mul]
    have h : p.second.α p.r.top = p.r.inc p.d * p.r.top := Step.stack_top p.rs
    rw [Step.push,h,map_mul p.second.inc,mul_assoc]
  · apply hbr
    simp only [inc,X,Z,MonoidHom.comp_apply]
    have h : p.third.α (p.second.inc p.r.top) = p.second.inc (p.r.inc p.e * p.r.top) :=
      (Step.stack_inc (Step.parallel p.rs p.rt p.st p.diamond) _).trans
        (congrArg p.second.inc (Step.stack_top p.rt))
    rw [Step.push,h,map_mul,map_mul,mul_assoc]
  apply hbr
  simp only [inc,Y,Z,MonoidHom.comp_apply]
  have h : p.third.α p.second.top = p.second.inc (p.r.inc p.f) * p.second.top :=
    Step.stack_top (Step.parallel p.rs p.rt p.st p.diamond)
  rw [Step.push,h,map_mul,mul_assoc]

end Triple

end Gruppen2048.Flat.V
