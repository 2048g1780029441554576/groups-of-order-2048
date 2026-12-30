module
public import Gruppen2048.FlatVForest
public import Gruppen2048.FlatVEdgeChange

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

def removed (v : Point) := v = pilot1 ∨ v = pilot2
def retained (v : Point) := ¬ removed v
def demoHeight (v : Point) := if v.a = 1 ∨ v.a = 2 then 1 else 0

def demoForest : Forest retained where
  height := demoHeight
  descend v h := by
    have hu : removed v := Classical.byContradiction h
    rcases hu with h₁|h₂
    · subst v
      exact ⟨pilot5,by decide +kernel,direct shear_checked⟩
    subst v
    exact ⟨pilot66,by decide +kernel,direct swapZ_checked⟩

theorem removed_card : Nat.card {v : Point // removed v} = 2 := by
  let f : Bool → {v : Point // removed v} :=
    fun b => if b then ⟨pilot1,.inl rfl⟩ else ⟨pilot2,.inr rfl⟩
  have hn : pilot1 ≠ pilot2 := by
    intro he
    exact (by decide +kernel : (1 : Form) ≠ 2) (congrArg Point.a he)
  have he : Function.Bijective f := by
    constructor
    · intro a b hab
      cases a <;> cases b
      · rfl
      · exact (hn (congrArg Subtype.val hab.symm)).elim
      · exact (hn (congrArg Subtype.val hab)).elim
      rfl
    rintro ⟨x,hx⟩
    rcases hx with rfl|rfl
    · exact ⟨true,rfl⟩
    exact ⟨false,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f he),Nat.card_eq_fintype_card]
  rfl

theorem retained_card : Nat.card {v : Point // retained v} = 23214 := by
  classical
  letI : Fintype Point := Fintype.ofFinite _
  have he := removed_card
  have hu := points
  rw [Nat.card_eq_fintype_card] at he hu
  unfold retained
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,hu,he]

theorem pruned : profileCount [4,3,1,1,1,1] ≤ 1502368 := by
  have hh := demoForest.profile_bound
  rw [retained_card] at hh
  exact hh

#print axioms pruned
end Gruppen2048.Flat.V
