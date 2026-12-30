module
public import Gruppen2048.FlatVRead
public import Gruppen2048.FlatVTriple

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

variable {i : Index} {G : Type} [Group G]

def OnThree (i : Index) (P : i.N → Prop) := P i.b ∧ P i.Z ∧ P i.H

theorem on_three (a b : i.N →* G) (q : G) (h : OnThree i (fun x => a x*q = q*b x)) :
    ∀ x, a x*q = q*b x := by
  apply Step.shrink
  exact Images.determine (eq_mul_inv_iff_mul_eq.mpr h.1) (eq_mul_inv_iff_mul_eq.mpr h.2.1)
    (eq_mul_inv_iff_mul_eq.mpr h.2.2)

structure Lift (i : Index) where
  img : Images i.N
  q : i.N

namespace Lift
variable (a b : Lift i)

def go := a.img.read (i:=i)

structure OK : Prop where
  laws : a.img.Law i
  fix : a.go a.q = a.q
  cross : OnThree i fun x => a.go (a.go x) * a.q = a.q*x

structure Pair (d : i.N) : Prop where
  cross : OnThree i fun x => b.go (a.go x) * d = d * a.go (b.go x)
  lower : d * a.go d * a.q = b.go a.q
  upper : b.go d * d * a.go b.q = b.q

variable {a b}

def step (h : a.OK) : Step i.N where
  α := h.laws.hom
  q := a.q
  fix := h.fix
  cross := on_three (h.laws.hom.comp h.laws.hom) (MonoidHom.id _) a.q h.cross

theorem over {d : i.N} (u : a.OK) (v : b.OK) (h : a.Pair b d) :
    Step.Over (step u) (step v) d :=
  ⟨on_three (v.laws.hom.comp u.laws.hom) (u.laws.hom.comp v.laws.hom) d h.cross,h.lower,h.upper⟩

def data (r : Step i.N) : Lift i := ⟨view r.α,r.q⟩

@[simp] theorem data_go (r : Step i.N) (x : i.N) : (data r).go x = r.α x := Images.eval _ _

theorem data_ok (r : Step i.N) : (data r).OK := by
  refine ⟨Images.view_law r.α,?_,?_⟩
  · rw [data_go];exact r.fix
  have he (x : i.N) : (data r).go ((data r).go x) * r.q = r.q*x := by
    rw [data_go,data_go];exact r.cross x
  exact ⟨he _,he _,he _⟩

theorem data_pair {r s : Step i.N} {d : i.N} (h : Step.Over r s d) :
    (data r).Pair (data s) d := by
  have he (x : i.N) : (data s).go ((data r).go x) * d = d * (data r).go ((data s).go x) := by
    simp only [data_go];exact h.cross x
  refine ⟨⟨he _,he _,he _⟩,?_,?_⟩
  · simp only [data_go];exact h.lower
  simp only [data_go];exact h.upper

theorem step_data (r : Step i.N) : step (data_ok r) = r := by
  have hu : (data_ok r).laws.hom = r.α := by ext x;exact Images.eval _ _
  unfold step
  congr

end Lift

structure Recipe (i : Index) where
  r : Lift i
  s : Lift i
  t : Lift i
  d : i.N
  e : i.N
  f : i.N

namespace Recipe
variable (p : Recipe i)

structure OK : Prop where
  hr : p.r.OK
  hs : p.s.OK
  ht : p.t.OK
  rs : p.r.Pair p.s p.d
  rt : p.r.Pair p.t p.e
  st : p.s.Pair p.t p.f
  diamond : p.f * p.s.go p.e * p.d = p.t.go p.d * p.e * p.r.go p.f

def realize {p : Recipe i} (h : p.OK) : Triple i.N :=
  ⟨Lift.step h.hr,Lift.step h.hs,Lift.step h.ht,p.d,p.e,p.f,Lift.over h.hr h.hs h.rs,
    Lift.over h.hr h.ht h.rt,Lift.over h.hs h.ht h.st,h.diamond⟩

def data (a : Triple i.N) : Recipe i :=
  ⟨Lift.data a.r,Lift.data a.s,Lift.data a.t,a.d,a.e,a.f⟩

theorem data_ok (a : Triple i.N) : (data a).OK := by
  refine ⟨Lift.data_ok _,Lift.data_ok _,Lift.data_ok _,Lift.data_pair a.rs,Lift.data_pair a.rt,
    Lift.data_pair a.st,?_⟩
  simp only [data,Lift.data_go]
  exact a.diamond

theorem roundtrip (a : Triple i.N) : realize (data_ok a) = a := by
  have he (x y : Triple i.N) (hr : x.r = y.r) (hs : x.s = y.s) (ht : x.t = y.t)
      (hd : x.d = y.d) (hu : x.e = y.e) (hf : x.f = y.f) : x = y := by
    cases x;cases y;congr
  exact he _ _ (Lift.step_data a.r) (Lift.step_data a.s) (Lift.step_data a.t) rfl rfl rfl

theorem inverse {p : Recipe i} (h : p.OK) : data (realize h) = p := by
  simp only [data,realize,Lift.data,Lift.step,Images.Law.hom_view]

end Recipe
end Gruppen2048.Flat.V
