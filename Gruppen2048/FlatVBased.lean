module
public import Gruppen2048.FlatVOrdered

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L LastPair ThirdSingle
variable {i : Index} {p : Triple i.N}

def Based (p : Triple i.N) :=
  ∀ t : Triple i.N, Reduced t → ∀ e : t.M ≃* p.M, (∀ a, e (t.inc a) = p.inc a) → price p ≤ price t

theorem Based.exchange (c : Based p) (h : Reduced p) {x y z : p.M}
    {a b d : i.N →* i.N} (ha : Carries p x a) (hb : Carries p y b) (hd : Carries p z d)
    (hx : Normalized a) (hy : Normalized b) (hz : Normalized d) (hs : Spans p x y z) :
    price p ≤ 3 * weight a + 2 * weight b + weight d := by
  have hu : series p.M 1 ≤ p.inc.range := by
    rw [h.first_eq]
    rintro _ ⟨k,_,rfl⟩
    exact ⟨k,rfl⟩
  obtain ⟨t,ht⟩ := triple_of p.inc p.inj hu x y z
  have ho := hs.onto ht
  have hv := necessary h.shape p.inj (h.reached p.own).1 (h.reached p.own).2 ht ho
  have hr := ha.eq ht.one
  have hs' := hb.eq ht.two
  have ht' := hd.eq ht.three
  have r : Reduced t := ⟨hv,hr.symm ▸ hx,hs'.symm ▸ hy,ht'.symm ▸ hz⟩
  have he : Nat.card t.M = Nat.card p.M := by rw [t.card,p.card]
  have hh := c t r (MulEquiv.ofBijective ht.hom
    ((Nat.bijective_iff_surjective_and_card _).mpr ⟨ho,he⟩)) ht.base
  simpa only [price,hr,hs',ht'] using hh

theorem Based.order (c : Based p) (h : Reduced p) : Ordered p := by
  have x : Carries p p.X p.r.α := p.own.one.push
  have y : Carries p p.Y p.s.α := p.own.two.push
  have z : Carries p p.Z p.t.α := p.own.three.push
  have back {D : Subgroup p.M} (hd : ∀ a, p.inc a ∈ D) {k : i.N} {x y : p.M}
      (hx : x ∈ D) (hm : p.inc k * (x*y) ∈ D) : y ∈ D :=
    (D.mul_mem_cancel_left hx).mp ((D.mul_mem_cancel_left (hd k)).mp hm)
  refine ⟨h,?_,?_,?_,?_,?_,?_⟩
  · have hh := Based.exchange c h y x z h.two h.one h.three
      (fun _ _ hy hx hz => ⟨hx,hy,hz⟩)
    unfold price at hh;omega
  · have hh := Based.exchange c h x z y h.one h.three h.two
      (fun _ _ hx hz hy => ⟨hx,hy,hz⟩)
    unfold price at hh;omega
  · intro k _ hn
    have hh := Based.exchange c h x ((x.prod y).twist k) z h.one hn h.three
      (fun _ hd hx hy hz => ⟨hx,back hd hx hy,hz⟩)
    unfold price at hh;omega
  · intro k _ hn
    have hh := Based.exchange c h x y ((x.prod z).twist k) h.one h.two hn
      (fun _ hd hx hy hz => ⟨hx,hy,back hd hx hz⟩)
    unfold price at hh;omega
  · intro k _ hn
    have hh := Based.exchange c h x y ((y.prod z).twist k) h.one h.two hn
      (fun _ hd hx hy hz => ⟨hx,hy,back hd hy hz⟩)
    unfold price at hh;omega
  intro k _ hn
  have hh := Based.exchange c h x y (((x.prod y).prod z).twist k) h.one h.two hn
    (fun _ hd hx hy hz => ⟨hx,hy,back hd (mul_mem hx hy) hz⟩)
  unfold price at hh;omega

theorem based_exists (h : Reduced p) :
    ∃ t : Triple i.N, Ordered t ∧ ∃ e : t.M ≃* p.M, ∀ k, e (t.inc k) = p.inc k := by
  classical
  let P (n : ℕ) := ∃ t : Triple i.N, Reduced t ∧ price t = n ∧
    ∃ e : t.M ≃* p.M, ∀ k, e (t.inc k) = p.inc k
  have he : ∃ n, P n := ⟨_,p,h,rfl,MulEquiv.refl _,fun _ => rfl⟩
  obtain ⟨t,ht,hp,e,hu⟩ := Nat.find_spec he
  refine ⟨t,Based.order ?_ ht,e,hu⟩
  intro s hs a ha
  rw [hp]
  exact Nat.find_min' he ⟨_,hs,rfl,a.trans e,fun k => by rw [MulEquiv.trans_apply,ha,hu]⟩

end Gruppen2048.Flat.V
