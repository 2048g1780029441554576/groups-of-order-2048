module
public import Gruppen2048.FlatWBase

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Fast
variable {i : Index} {k : ℕ} {m : M} {G : Type} [Group G]

theorem comm_eq {x y d : G} (h : x*y = d*(y*x)) : d = ⁅x,y⁆ := by
  rw [commutatorElement_def,h];group

theorem body_ok (c : Pack G k m) (g : Images G) (t : G)
    (h : body m i ⟨c.code g.B,c.code t,c.code g.Z,c.code g.H⟩) :
    t = g.T ∧ g.Law i ∧ g.read i.W ≠ 1 ∧ g.read i.H ≠ 1 ∧ g.read i.H ≠ g.read i.W := by
  have he (a : Bool) (x : G) : (if a then c.code x else 0) = c.code (if a then x else 1) := by
    cases a <;> simp [c.unit]
  have hz (x : G) : c.code x = 0 ↔ x = 1 := by rw [← c.unit,c.inj.eq_iff]
  simp only [body,c.pow_code,he,c.mul,c.inj.eq_iff,hz,ne_eq] at h
  obtain ⟨ht,hh,hs,hb,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hw,hn,hu⟩ := h
  have he' : t = g.T := comm_eq ht
  subst t
  have hg : g.Law i := (body_iff _ _).mp
    ⟨hh,hs,hb,h₁,h₂,h₃,h₄,mul_inv_eq_iff_eq_mul.mpr h₅,mul_inv_eq_iff_eq_mul.mpr h₆,h₇⟩
  have hW : g.read i.W = g.B^4 := by
    rw [← hg.hom_apply,Index.W,← last_bit,map_pow,map_pow]
    exact congrArg (· ^ (4:ℕ)) (congrArg Images.B hg.hom_view)
  have hH : g.read i.H = g.H := (hg.hom_apply _).symm.trans (congrArg Images.H hg.hom_view)
  rw [hW,hH]
  exact ⟨rfl,hg,hw,hn,hu⟩

theorem push_ok (c : Pack G k m) (g : Images G) (x : G) (s : Step i.N) (a : Addr i)
    (hg : g.Law i) (he : s.α = act a)
    (h : push m (encode c g) (c.code x) a s.q) : Push g x s := by
  simp only [push,read_code,c.mul,c.inj.eq_iff] at h
  rw [← act_view] at h
  simp only [encode,c.mul,c.inj.eq_iff] at h
  have hb : g.read i.b = g.B := (hg.hom_apply _).symm.trans (congrArg Images.B hg.hom_view)
  have hz : g.read i.Z = g.Z := (hg.hom_apply _).symm.trans (congrArg Images.Z hg.hom_view)
  have hh : g.read i.H = g.H := (hg.hom_apply _).symm.trans (congrArg Images.H hg.hom_view)
  simp only [Push,OnThree,he,hb,hz,hh]
  exact h

theorem cross_ok (c : Pack G k m) (g : Images G) (x y : G) (a : i.N)
    (h : m (c.code x) (c.code y) = m (read m (encode c g) (num a)) (m (c.code y) (c.code x))) :
    g.read a = ⁅x,y⁆ := by
  rw [read_code,c.mul,c.mul,c.mul] at h
  exact comm_eq (c.inj h)
end Fast
end Gruppen2048.Flat.V
