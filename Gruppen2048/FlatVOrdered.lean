module
public import Gruppen2048.FlatVExchange

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L
variable {i : Index} {p : Triple i.N}

def Lower (b a : i.N →* i.N) := ∀ k ∈ i.phi,
  Normalized (shifted a k) → weight b ≤ weight (shifted a k)

structure Ordered (p : Triple i.N) : Prop extends Reduced p where
  xy : weight p.r.α ≤ weight p.s.α
  yz : weight p.s.α ≤ weight p.t.α
  yx : Lower p.s.α (p.r.α.comp p.s.α)
  zx : Lower p.t.α (p.r.α.comp p.t.α)
  zy : Lower p.t.α (p.s.α.comp p.t.α)
  zxy : Lower p.t.α ((p.r.α.comp p.s.α).comp p.t.α)

theorem Cheapest.order (c : Cheapest p) (h : Reduced p) : Ordered p := by
  have x : Carries p p.X p.r.α := p.own.one.push
  have y : Carries p p.Y p.s.α := p.own.two.push
  have z : Carries p p.Z p.t.α := p.own.three.push
  have back {D : Subgroup p.M} (hd : ∀ a, p.inc a ∈ D) {k : i.N} {x y : p.M}
      (hx : x ∈ D) (hm : p.inc k * (x*y) ∈ D) : y ∈ D :=
    (D.mul_mem_cancel_left hx).mp ((D.mul_mem_cancel_left (hd k)).mp hm)
  refine ⟨h,?_,?_,?_,?_,?_,?_⟩
  · have hh := c.exchange h y x z h.two h.one h.three
      (fun _ _ hy hx hz => ⟨hx,hy,hz⟩)
    unfold price at hh;omega
  · have hh := c.exchange h x z y h.one h.three h.two
      (fun _ _ hx hz hy => ⟨hx,hy,hz⟩)
    unfold price at hh;omega
  · intro k _ hn
    have hh := c.exchange h x ((x.prod y).twist k) z h.one hn h.three
      (fun _ hd hx hy hz => ⟨hx,back hd hx hy,hz⟩)
    unfold price at hh;omega
  · intro k _ hn
    have hh := c.exchange h x y ((x.prod z).twist k) h.one h.two hn
      (fun _ hd hx hy hz => ⟨hx,hy,back hd hx hz⟩)
    unfold price at hh;omega
  · intro k _ hn
    have hh := c.exchange h x y ((y.prod z).twist k) h.one h.two hn
      (fun _ hd hx hy hz => ⟨hx,hy,back hd hy hz⟩)
    unfold price at hh;omega
  intro k _ hn
  have hh := c.exchange h x y (((x.prod y).prod z).twist k) h.one h.two hn
    (fun _ hd hx hy hz => ⟨hx,hy,back hd (mul_mem hx hy) hz⟩)
  unfold price at hh;omega

theorem ordered_iff {G : Type} [Group G] [Finite G] : Shape G 4 3 2 ↔
    ∃ (i : Index) (t : Triple i.N), Ordered t ∧ Nonempty (t.M ≃* G) := by
  constructor
  · intro hg
    obtain ⟨i,p,h,⟨a⟩⟩ := reduced_iff.mp hg
    obtain ⟨t,ht,c,⟨b⟩⟩ := cheapest_exists h
    exact ⟨i,t,c.order ht,⟨b.trans a⟩⟩
  rintro ⟨i,t,h,⟨e⟩⟩
  exact h.shape.iso e
end Gruppen2048.Flat.V
