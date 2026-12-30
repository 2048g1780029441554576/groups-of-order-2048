module
public import Gruppen2048.FlatWLift
public import Gruppen2048.FlatWKey

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Steps
variable {K : Type} {f : Param → K} {u v : Param} {e : GroupOf u ≃* GroupOf v}

def Flip (f : Param → K) (u : Param) (a b c : Bool) :=
  ∃ (w : Param) (g : GroupOf w ≃* GroupOf u), Aligned g ∧ f w = f u ∧
    g (triple w).X = (if a then baseH u * (triple u).X else (triple u).X) ∧
    g (triple w).Y = (if b then baseH u * (triple u).Y else (triple u).Y) ∧
    g (triple w).Z = (if c then baseH u * (triple u).Z else (triple u).Z)

structure Flips (f : Param → K) : Prop where
  moves : ∀ u : Param, u.1.s.i.rho = false →
    Flip f u true false false ∧ Flip f u false true false ∧ Flip f u false false true

theorem Flips.first (s : Flips f) (h : Aligned e)
    (hx : Drift (triple v) (e (triple u).X) (triple v).X)
    (hy : Off (lastBit v) (e (triple u).Y) (triple v).Y)
    (hz : Off (lastBit v) (e (triple u).Z) (triple v).Z) : f u = f v := by
  rcases hx with hx|⟨hc,hx⟩
  · exact congrArg f (h.equal hx hy hz)
  obtain ⟨w,g,hg,fg,x,y,z⟩ := (s.moves u (by rw [h.site];exact hc)).1
  simp only [Bool.false_eq_true,↓reduceIte] at x y z
  rw [← fg]
  apply congrArg f
  apply (hg.trans h).equal
  · rw [MulEquiv.trans_apply,x,map_mul,h.2.2];exact hx
  · rw [MulEquiv.trans_apply,y];exact hy
  rw [MulEquiv.trans_apply,z];exact hz

theorem Flips.second (s : Flips f) (h : Aligned e)
    (hx : Drift (triple v) (e (triple u).X) (triple v).X)
    (hy : Drift (triple v) (e (triple u).Y) (triple v).Y)
    (hz : Off (lastBit v) (e (triple u).Z) (triple v).Z) : f u = f v := by
  rcases hy with hy|⟨hc,hy⟩
  · exact s.first h hx hy hz
  obtain ⟨w,g,hg,fg,x,y,z⟩ := (s.moves u (by rw [h.site];exact hc)).2.1
  simp only [Bool.false_eq_true,↓reduceIte] at x y z
  rw [← fg]
  apply s.first (hg.trans h)
  · rw [MulEquiv.trans_apply,x];exact hx
  · rw [MulEquiv.trans_apply,y,map_mul,h.2.2];exact hy
  rw [MulEquiv.trans_apply,z];exact hz

theorem Flips.fixed (s : Flips f) : Fixed f := by
  intro u v e h he
  obtain ⟨hx,hy,hz⟩ := h.drifts he
  rcases hz with hz|⟨hc,hz⟩
  · exact s.second h hx hy hz
  obtain ⟨w,g,hg,fg,x,y,z⟩ := (s.moves u (by rw [h.site];exact hc)).2.2
  simp only [Bool.false_eq_true,↓reduceIte] at x y z
  rw [← fg]
  apply s.second (hg.trans h)
  · rw [MulEquiv.trans_apply,x];exact hx
  · rw [MulEquiv.trans_apply,y];exact hy
  rw [MulEquiv.trans_apply,z,map_mul,h.2.2];exact hz

structure Elementary (f : Param → K) : Prop where
  b : BMoves f
  z : ZMoves f
  outer : Outer f
  shear : Shears f
  flip : Flips f

theorem Elementary.same (s : Elementary f) : Same f := s.shear.same s.flip.fixed
theorem Elementary.holdB (s : Elementary f) : ∀ u v, HoldB u v → f u = f v :=
  s.outer.hold s.z s.same
theorem Elementary.holdZH (s : Elementary f) : ∀ u v, HoldZH u v → f u = f v :=
  s.b.hold s.same

theorem Elementary.invariant (s : Elementary f) (e : label u = label v) : f u = f v :=
  distinct_by s.holdB s.holdZH e

end Steps

theorem Forest.exact_of_elementary (h : Steps.Elementary Forest.classIndex) :
    profileCount [4,3,1,1,1,1] = 52719 := Forest.by_steps h.b h.z h.outer h.same

#print axioms Steps.Elementary.holdB
#print axioms Steps.Elementary.holdZH
#print axioms Forest.exact_of_elementary
end Gruppen2048.Flat.V
