module
public import Gruppen2048.FlatVEdge
public import Gruppen2048.FlatVBound

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

instance : Finite Point := Nat.finite_of_card_ne_zero (by rw [points];decide +kernel)

def Reduce (v w : Point) := ∀ b : Form, ∃ c : Form, label (w,c) = label (v,b)

theorem direct {v w : Point} {e : ProofRow} {a : Form}
    (h : e.check (w,a) (v,0)) : Reduce v w :=
  fun b => ⟨_,(e.use h).all b⟩

theorem reverse {v w : Point} {e : ProofRow} {a : Form}
    (h : e.check (w,a) (v,0))
    (hs : Function.Surjective fun b => change6 a (e.cols.pull w.s (unpack6 b))) : Reduce w v := by
  intro b
  obtain ⟨c,rfl⟩ := hs b
  exact ⟨c,((e.use h).all c).symm⟩

structure Forest (R : Point → Prop) where
  height : Point → ℕ
  descend : ∀ v, ¬ R v → ∃ w, height w < height v ∧ Reduce v w

namespace Forest
variable {R : Point → Prop} (d : Forest R)

abbrev Roots (R : Point → Prop) := {w : Point // R w} × Form

def param (a : Roots R) : Param := (a.1.val,a.2)
noncomputable def name (a : Roots R) := label (param a)

include d

theorem reach (v : Point) (b : Form) : ∃ w : Roots R, name w = label (v,b) := by
  induction v using WellFounded.induction (measure d.height).wf generalizing b with
  | h v ih =>
    by_cases hr : R v
    · exact ⟨(⟨v,hr⟩,b),rfl⟩
    obtain ⟨w,hw,hh⟩ := d.descend v hr
    obtain ⟨c,hc⟩ := hh b
    obtain ⟨k,hk⟩ := ih w hw c
    exact ⟨k,hk.trans hc⟩

theorem onto : Function.Surjective (name (R:=R)) := by
  intro k
  obtain ⟨⟨v,b⟩,he⟩ := label_onto k
  obtain ⟨x,hx⟩ := d.reach v b
  exact ⟨x,hx.trans he⟩

theorem upper_bound : Nat.card Target ≤ Nat.card {w : Point // R w} * 64 := by
  have he := Nat.card_le_card_of_surjective _ d.onto
  rw [Roots,Nat.card_prod,Form,Nat.card_fin] at he
  exact he

theorem profile_bound : profileCount [4,3,1,1,1,1] ≤ 16672 + Nat.card {w : Point // R w} * 64 := by
  rw [sum_431111,Chain.fall43]
  exact Nat.add_le_add_left d.upper_bound _

theorem final_of {A : Type} (size : Nat.card A = 36047) (rep : A → Roots R)
    (cover : ∀ w : Roots R, ∃ a : A, name (rep a) = name w)
    (sep : ∀ a b, ∀ e : ProofRow, e.check (param (rep a)) (param (rep b)) → a = b) :
    profileCount [4,3,1,1,1,1] = 52719 := by
  have bij : Function.Bijective (name ∘ rep) := by
    constructor
    · intro a b he
      obtain ⟨e,he⟩ := (certified (param (rep a)) (param (rep b))).mp he
      exact sep a b e he
    intro k
    obtain ⟨w,hw⟩ := d.onto k
    obtain ⟨a,ha⟩ := cover w
    exact ⟨a,ha.trans hw⟩
  apply (reduce_431111 Chain.fall43).mpr
  exact (Nat.card_congr (Equiv.ofBijective _ bij)).symm.trans size

end Forest

#print axioms points
#print axioms parameters
#print axioms upper
#print axioms Forest.final_of
end Gruppen2048.Flat.V
