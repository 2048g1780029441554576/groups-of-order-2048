module
public import Gruppen2048.FlatVLink

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L LastPair ThirdSingle
variable {i : Index} {p : Triple i.N}

def Carries (p : Triple i.N) (x : p.M) (a : i.N →* i.N) :=
  ∀ y, x*p.inc y = p.inc (a y)*x

namespace Carries
variable {x y : p.M} {a b : i.N →* i.N}

theorem prod (h : Carries p x a) (k : Carries p y b) :
    Carries p (x*y) (a.comp b) := by
  intro z
  rw [mul_assoc,k,← mul_assoc,h,mul_assoc,MonoidHom.comp_apply]

theorem twist (h : Carries p x a) (k : i.N) :
    Carries p (p.inc k*x) (shifted a k) := by
  intro z
  rw [mul_assoc,h,shift_apply,map_mul,map_mul,map_inv]
  group

theorem eq {s : Step i.N} (h : Carries p x a) (u : Stamp p.inc x s) : s.α = a := by
  ext k
  exact p.inj (mul_right_cancel ((u.push k).symm.trans (h k)))

end Carries

def Spans (p : Triple i.N) (x y z : p.M) :=
  ∀ D : Subgroup p.M, (∀ a, p.inc a ∈ D) → x ∈ D → y ∈ D → z ∈ D →
    p.X ∈ D ∧ p.Y ∈ D ∧ p.Z ∈ D

theorem Spans.onto {t : Triple i.N} {x y z : p.M} (h : Spans p x y z)
    (u : t.Fits p.inc x y z) : Function.Surjective u.hom := by
  let D := u.hom.range
  have ha (a : i.N) : p.inc a ∈ D := ⟨_,u.base _⟩
  obtain ⟨hx,hy,hz⟩ := h D ha ⟨_,u.xval⟩ ⟨_,u.yval⟩ ⟨_,u.zval⟩
  have part (b : Bool) {w : p.M} (hw : w ∈ D) : (if b then w else 1) ∈ D := by
    split;exact hw;exact one_mem _
  intro g
  obtain ⟨k,l,m,n,rfl⟩ := p.all g
  exact mul_mem (mul_mem (mul_mem (ha _) (part l hx)) (part m hy)) (part n hz)

def price (p : Triple i.N) := 3 * weight p.r.α + 2 * weight p.s.α + weight p.t.α

def Cheapest (p : Triple i.N) :=
  ∀ t : Triple i.N, Reduced t → Nonempty (t.M ≃* p.M) → price p ≤ price t

theorem Cheapest.exchange (c : Cheapest p) (h : Reduced p) {x y z : p.M}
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
  have hh := c t r ⟨MulEquiv.ofBijective ht.hom
    ((Nat.bijective_iff_surjective_and_card _).mpr ⟨ho,he⟩)⟩
  simpa only [price,hr,hs',ht'] using hh

theorem cheapest_exists (h : Reduced p) :
    ∃ t : Triple i.N, Reduced t ∧ Cheapest t ∧ Nonempty (t.M ≃* p.M) := by
  classical
  let P (n : ℕ) := ∃ t : Triple i.N, Reduced t ∧ Nonempty (t.M ≃* p.M) ∧ price t = n
  have he : ∃ n, P n := ⟨_,p,h,⟨MulEquiv.refl _⟩,rfl⟩
  obtain ⟨t,ht,⟨e⟩,hp⟩ := Nat.find_spec he
  refine ⟨t,ht,?_,⟨e⟩⟩
  rintro s hs ⟨a⟩
  rw [hp]
  exact Nat.find_min' he ⟨_,hs,⟨a.trans e⟩,rfl⟩
end Gruppen2048.Flat.V
