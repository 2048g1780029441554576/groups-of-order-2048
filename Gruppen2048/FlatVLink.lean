module
public import Gruppen2048.FlatVKernelInj
public import Gruppen2048.FlatVBranch

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L LastPair ThirdSingle
variable {i : Index} {G : Type} [Group G] {p : Triple i.N}

def Push (u : Images G) (x : G) (s : Step i.N) :=
  x*x = u.read s.q ∧ OnThree i (fun a => x*u.read a = u.read (s.α a)*x)

theorem push_iff {u : Images G} (h : u.Law i) (x : G) (s : Step i.N) :
    Push u x s ↔ Stamp h.hom x s := by
  constructor
  · rintro ⟨hq,hp⟩
    refine ⟨hq,fun a => ?_⟩
    exact (on_three (h.hom.comp s.α) h.hom x
      ⟨hp.1.symm,hp.2.1.symm,hp.2.2.symm⟩ a).symm
  intro hs
  exact ⟨hs.sq,hs.push _,hs.push _,hs.push _⟩

structure Link (p : Triple i.N) (u : Images G) (x y z : G) : Prop where
  laws : u.Law i
  strong : u.read i.W ≠ 1 ∧ u.read i.H ≠ 1 ∧ u.read i.H ≠ u.read i.W
  outside : Free u.Z x y z
  one : Push u x p.r
  two : Push u y p.s
  three : Push u z p.t
  a : u.read p.d = ⁅y,x⁆
  b : u.read p.e = ⁅z,x⁆
  c : u.read p.f = ⁅z,y⁆

namespace Link
variable {u : Images G} {x y z : G}

theorem fit (h : Link p u x y z) : p.Fits h.laws.hom x y z :=
  ⟨(push_iff h.laws _ _).mp h.one,(push_iff h.laws _ _).mp h.two,
    (push_iff h.laws _ _).mp h.three,h.a,h.b,h.c⟩

theorem inj (h : Link p u x y z) (hp : Valid p) : Function.Injective h.fit.hom := by
  have he : h.laws.hom i.Z = u.Z := congrArg Images.Z h.laws.hom_view
  exact h.fit.inj_of hp (by rw [he];exact h.outside) ((Index.kernel_iff _).mpr h.strong)

theorem realizes (h : Link p u x y z) (hp : Valid p) (hc : Nat.card G = 2048) :
    Nonempty (p.M ≃* G) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hc];decide)
  exact ⟨MulEquiv.ofBijective h.fit.hom ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨h.inj hp,by rw [p.card,i.size,hc]⟩)⟩

theorem from_iso (hp : Valid p) (e : p.M ≃* G) :
    Link p (view (e.toMonoidHom.comp p.inc)) (e p.X) (e p.Y) (e p.Z) := by
  let j := e.toMonoidHom.comp p.inc
  have hc : Function.Injective j := e.injective.comp p.inj
  have h := Images.view_law j
  have he : h.hom = j := by ext a;exact Images.eval _ _
  have aux {a : p.M} {s : Step i.N} (hs : Stamp p.inc a s) : Push (view j) (e a) s := by
    rw [push_iff h,he]
    exact ⟨by rw [← map_mul,hs.sq];rfl,fun x => by
      change e a * e (p.inc x) = e (p.inc (s.α x))*e a
      rw [← map_mul,hs.push,map_mul]⟩
  refine ⟨h,?_,hp.free.transport e,aux p.own.one,aux p.own.two,aux p.own.three,?_,?_,?_⟩
  · simp only [Images.eval]
    exact (Index.kernel_iff j).mp hc
  · rw [Images.eval,MonoidHom.comp_apply,p.own.a,map_commutatorElement];rfl
  · rw [Images.eval,MonoidHom.comp_apply,p.own.b,map_commutatorElement];rfl
  rw [Images.eval,MonoidHom.comp_apply,p.own.c,map_commutatorElement];rfl

end Link

theorem iso_iff (hp : Valid p) (hc : Nat.card G = 2048) :
    Nonempty (p.M ≃* G) ↔ ∃ (u : Images G) (x y z : G), Link p u x y z := by
  constructor
  · rintro ⟨e⟩
    exact ⟨_,_,_,_,Link.from_iso hp e⟩
  rintro ⟨u,x,y,z,h⟩
  exact h.realizes hp hc
end Gruppen2048.Flat.V
