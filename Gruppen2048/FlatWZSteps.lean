module
public import Gruppen2048.FlatWBSteps

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open LastPair ThirdSingle
namespace Steps
variable {G : Type} [Group G] {K : Type} {f : Param → K} {u v : Param} {b z h : G} {a : K}

def AnyH (f : Param → K) (a : K) (b z : G) := ∃ h, Seen f a b z h

theorem AnyH.map {D : Type} [Group D] (c : AnyH f a b z) (e : G ≃* D) :
    AnyH f a (e b) (e z) := by
  obtain ⟨_,hu⟩ := c
  exact ⟨_,hu.map e⟩

structure ZMoves (f : Param → K) : Prop where
  moves : ∀ u, let b := baseB u; let z := baseZ u; let h := baseH u
    AnyH f (f u) b (b*z) ∧ AnyH f (f u) b (⁅b,z⁆*z) ∧
    AnyH f (f u) b (z^3) ∧ AnyH f (f u) b (z*h) ∧ Seen f (f u) b z (h*b^4)

theorem ZMoves.apply (m : ZMoves f) (c : Seen f a b z h) :
    AnyH f a b (b*z) ∧ AnyH f a b (⁅b,z⁆*z) ∧
    AnyH f a b (z^3) ∧ AnyH f a b (z*h) ∧ Seen f a b z (h*b^4) := by
  obtain ⟨u,⟨e,rfl,rfl,rfl⟩,rfl⟩ := c
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := m.moves u
  simpa only [map_mul,map_pow,map_commutatorElement] using
    And.intro (h₁.map e) (And.intro (h₂.map e) (And.intro (h₃.map e) (And.intro (h₄.map e) (h₅.map e))))

theorem ZMoves.mult (m : ZMoves f) (c : AnyH f a b z) (n : ℕ) :
    AnyH f a b (b^n*z) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    obtain ⟨h,ch⟩ := ih
    rw [pow_succ',mul_assoc]
    exact (m.apply ch).1

theorem ZMoves.shift (m : ZMoves f) (c : AnyH f a b z) : AnyH f a b (⁅b,z⁆*z) := by
  obtain ⟨_,ch⟩ := c
  exact (m.apply ch).2.1

theorem ZMoves.twice (m : ZMoves f) (c : AnyH f a b z) :
    AnyH f a b ((⁅b,⁅b,z⁆⁆*⁅b,z⁆^2)*z) := by
  rw [show (⁅b,⁅b,z⁆⁆*⁅b,z⁆^2)*z = ⁅b,⁅b,z⁆*z⁆*(⁅b,z⁆*z) by
    simp only [commutatorElement_def,pow_two];group]
  exact m.shift (m.shift c)

variable [Finite G]

theorem AnyH.frame (c : AnyH f a b z) : ∃ p : Frame G 6, p.w = b ∧ p.z = z := by
  obtain ⟨_,u,hu,_⟩ := c
  obtain ⟨p,_,hb,hz,_⟩ := hu.frame
  exact ⟨p,hb,hz⟩

theorem ZMoves.raise (m : ZMoves f) (c : AnyH f a b z) {x : G}
    (hx : x*z⁻¹ ∈ series G 2) : AnyH f a b x := by
  obtain ⟨p,_,_⟩ := c.frame
  let P := AnyH f a b
  refine descend (P:=P) p ?_ ?_ ?_ ?_ c hx
  · intro y hy
    obtain ⟨q,hb,hz⟩ := AnyH.frame hy
    apply left (P:=P) (m.shift hy)
    · rw [← hb,← hz];exact q.hr
    rw [← hb,← hz];exact q.nr
  · intro y hy
    obtain ⟨q,hb,_⟩ := AnyH.frame hy
    apply left (P:=P) (m.mult hy 2)
    · rw [← hb];exact q.hs
    rw [← hb];exact q.ns
  · intro y hy
    obtain ⟨q,hb,hz⟩ := AnyH.frame hy
    apply left (P:=P) (m.twice hy)
    · rw [← hb,← hz]
      exact mul_mem q.hc (q.s _ q.hr)
    rw [← hb,← hz]
    exact fun hh => q.nv ((Subgroup.mul_mem_cancel_left _ q.c_five).mp hh)
  intro y hy
  obtain ⟨q,hb,_⟩ := AnyH.frame hy
  apply left (P:=P) (m.mult hy 4)
  · rw [← hb];exact (w4 q).1
  rw [← hb,q.stop,Subgroup.mem_bot]
  exact (w4 q).2

end Steps
end Gruppen2048.Flat.V
