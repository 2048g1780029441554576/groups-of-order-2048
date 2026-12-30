module
public import Gruppen2048.FlatWElim
public import Gruppen2048.FlatWAlign

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Steps
open Bits
variable {u v w : Param} {e : GroupOf u ≃* GroupOf v}

noncomputable def matrix (e : GroupOf u ≃* GroupOf v) : Matrix :=
  ⟨proj (triple v) (e (triple u).X),proj (triple v) (e (triple u).Y),proj (triple v) (e (triple u).Z)⟩

theorem Aligned.advances (h : Aligned e) :
    (matrix e).advances (decide (u.1.s.x.val = 0)) (decide (u.1.s.y.val = 0)) := by
  have he := h.site
  obtain ⟨⟨s,a,ha,ca⟩,b⟩ := u
  obtain ⟨⟨t,c,hc,cc⟩,d⟩ := v
  change s = t at he
  subst t
  let r : Point := ⟨s,a,ha,ca⟩
  let q : Point := ⟨s,c,hc,cc⟩
  have hu : Standard (p:=r.model b) (t:=q.model d) e :=
    aligned_standard _ h.1 h.2.1 h.2.2
  have hr := Matrix.reg (Matrix.bij hu)
  have ht := hu.shows s.hi (r.fitsSite b) (q.valid d) (q.fitsSite d)
  exact Matrix.elim hr (Matrix.fits_of_tags (distinct_all s.i s.hi s.n).1 ht hr)

theorem Aligned.action (h : Aligned e) (x : GroupOf u) :
    (matrix e).mul (proj (triple u) x) = proj (triple v) (e x) := by
  have he := h.site
  obtain ⟨⟨s,a,ha,ca⟩,b⟩ := u
  obtain ⟨⟨t,c,hc,cc⟩,d⟩ := v
  change s = t at he
  subst t
  let r : Point := ⟨s,a,ha,ca⟩
  let q : Point := ⟨s,c,hc,cc⟩
  have hu : Standard (p:=r.model b) (t:=q.model d) e :=
    aligned_standard _ h.1 h.2.1 h.2.2
  exact Matrix.on_element hu x

def Matrix.comp (m n : Matrix) : Matrix := ⟨m.mul n.x,m.mul n.y,m.mul n.z⟩

theorem Aligned.comp (h : Aligned e) (g : GroupOf w ≃* GroupOf u) :
    matrix (g.trans e) = (matrix e).comp (matrix g) := by
  unfold Matrix.comp
  rw [show (matrix g).x = proj (triple u) (g (triple w).X) from rfl,
      show (matrix g).y = proj (triple u) (g (triple w).Y) from rfl,
      show (matrix g).z = proj (triple u) (g (triple w).Z) from rfl,
      h.action,h.action,h.action]
  rfl

theorem Matrix.elementary (m : Matrix) :
    m.comp unit.xy = m.xy ∧ m.comp unit.yx = m.yx ∧
    m.comp unit.xz = m.xz ∧ m.comp unit.yz = m.yz := by
  simp [comp,unit,xy,yx,xz,yz,mul,Fast.chooseVec,X,Y,Z,O,add,Bool.xor_comm]

variable {K : Type} {f : Param → K}

def AxisMove (f : Param → K) (u : Param) (m : Matrix) :=
  ∃ (w : Param) (g : GroupOf w ≃* GroupOf u), Aligned g ∧ matrix g = m ∧ f w = f u

structure Shears (f : Param → K) : Prop where
  first : ∀ u, u.1.s.x.val = 0 → AxisMove f u Matrix.unit.xy ∧ AxisMove f u Matrix.unit.xz
  second : ∀ u, u.1.s.y.val = 0 → AxisMove f u Matrix.unit.yx ∧ AxisMove f u Matrix.unit.yz

def Fixed (f : Param → K) :=
  ∀ (u v : Param) (e : GroupOf u ≃* GroupOf v), Aligned e → matrix e = Matrix.unit → f u = f v

theorem Shears.same (a : Shears f) (s : Fixed f) : Same f := by
  intro u v e hb hz hh
  have start : Aligned e := ⟨hb,hz,hh⟩
  suffices ∀ n : ℕ, ∀ (u : Param) (e : GroupOf u ≃* GroupOf v),
      Aligned e → (matrix e).cost < n → f u = f v from
    this _ _ _ start (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro u e he hl;omega
  | succ n ih =>
    intro r k hk hl
    have reduce {m t : Matrix} (h : AxisMove f r m) (hm : (matrix k).comp m = t)
        (lt : t.cost < (matrix k).cost) : f r = f v := by
      obtain ⟨w,g,hg,he,hw⟩ := h
      rw [← hw]
      apply ih w _ (hg.trans hk)
      rw [hk.comp,he,hm]
      omega
    obtain ⟨x,y,z,j⟩ := (matrix k).elementary
    rcases hk.advances with hu|⟨hx,h⟩|⟨hy,h⟩|⟨hx,h⟩|⟨hy,h⟩
    · exact s _ _ _ hk hu
    · exact reduce (a.first _ (of_decide_eq_true hx)).1 x h
    · exact reduce (a.second _ (of_decide_eq_true hy)).1 y h
    · exact reduce (a.first _ (of_decide_eq_true hx)).2 z h
    exact reduce (a.second _ (of_decide_eq_true hy)).2 j h

#print axioms Shears.same
end Steps
end Gruppen2048.Flat.V
