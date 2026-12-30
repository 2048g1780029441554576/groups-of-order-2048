module
public import Gruppen2048.FlatVForms
public import Gruppen2048.FlatTargets
public import Gruppen2048.ChainFall43

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L
abbrev Param := Point × Form
abbrev Target := Labels 4 3 2
abbrev Object (k : Target) := ((catalog 4 3 2).entry k).H

noncomputable section

def triple (u : Param) := u.1.model u.2
abbrev GroupOf (u : Param) := (triple u).M
def label (u : Param) : Target := (model_iff.mp (u.1.shape u.2)).choose

theorem realizes (u : Param) : Nonempty (Object (label u) ≃* GroupOf u) :=
  (model_iff.mp (u.1.shape u.2)).choose_spec

theorem label_onto : Function.Surjective label := by
  intro k
  obtain ⟨v,b,⟨e⟩⟩ := form_iff.mp ((catalog 4 3 2).entry k).shape
  obtain ⟨a⟩ := realizes (v,b)
  exact ⟨(v,b),(Flat.iso_iff _ _).mp ⟨a.trans e⟩⟩

theorem label_iff (u v : Param) : label u = label v ↔ Nonempty (GroupOf u ≃* GroupOf v) := by
  obtain ⟨a⟩ := realizes u
  obtain ⟨b⟩ := realizes v
  rw [← Flat.iso_iff]
  constructor
  · rintro ⟨e⟩;exact ⟨(a.symm.trans e).trans b⟩
  rintro ⟨e⟩;exact ⟨(a.trans e).trans b.symm⟩

def relation (u v : Param) :=
  ∃ (g : Images (GroupOf v)) (x y z : GroupOf v), Link (triple u) g x y z

theorem link_iff (u v : Param) : label u = label v ↔ relation u v := by
  rw [label_iff]
  exact iso_iff (u.1.valid u.2) (by rw [GroupOf,Triple.card,Index.size])

abbrev Types := Quot relation

def identify : Types → Target := Quot.lift label (fun a b => (link_iff a b).mpr)

theorem identify_bij : Function.Bijective identify := by
  constructor
  · intro a b
    induction a using Quot.inductionOn with
    | h a =>
      induction b using Quot.inductionOn with
      | h b => exact fun h => Quot.sound ((link_iff a b).mp h)
  intro k
  obtain ⟨x,hx⟩ := label_onto k
  exact ⟨Quot.mk _ x,hx⟩

theorem quotient_card : Nat.card Target = Nat.card Types :=
  (Nat.card_congr (Equiv.ofBijective identify identify_bij)).symm

theorem profile_quotient : profileCount [4,3,1,1,1,1] = 16672 + Nat.card Types := by
  rw [sum_431111,Chain.fall43,quotient_card]

end

#print axioms profile_quotient
end Gruppen2048.Flat.V
