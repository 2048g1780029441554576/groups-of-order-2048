module
public import Gruppen2048.FlatWTravel
public import Gruppen2048.FlatWBlocks

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Forest.Tables
open Planes
variable {d : Tables}

abbrev Last (d : Tables) (i : ℕ) := {q : Form // d.root i ∧ d.dist i q.val = 0}
abbrev Leaves (d : Tables) := Σ i : Fin count, d.Last i.val
def param (d : Tables) (r : d.Leaves) : Param := (d.pt r.1.val,r.2.val)

theorem last_card (d : Tables) (i : ℕ) : Nat.card (d.Last i) = d.weight i := by
  rw [Nat.card_eq_fintype_card,weight]
  by_cases h : d.root i
  · rw [ite_eq_left h,summ_eq]
    simp [Last,Fintype.card_subtype,h,Finset.sum_boole]
  simp [Last,Fintype.card_subtype,h]

theorem leaves_card (d : Tables) : Nat.card d.Leaves = summ d.weight count := by
  rw [Leaves,Nat.card_sigma,summ_eq]
  simp only [last_card]

theorem cover (h : d.ForestOK) (k : d.LinksOK) (g : d.PathsOK) :
    Function.Surjective (label ∘ d.param) := by
  intro a
  obtain ⟨⟨p,q⟩,hp⟩ := label_onto a
  obtain ⟨i,rfl⟩ := h.listing.2 p
  obtain ⟨hi,he⟩ := h.travel i.isLt unit q 7
  unfold nameAt at he
  rw [get_unit] at he
  have hr := (h i.val i.isLt).2.2
  obtain ⟨r,hz,hh⟩ := h.rest k g hi hr (get (d.act i.val unit 7) q)
  exact ⟨⟨⟨_,hi⟩,⟨r,hr,hz⟩⟩,hh.trans (he.trans hp)⟩

structure Verified (d : Tables) : Prop where
  tree : d.vertices.Band 0 count 0
  links : d.loops.Band 0 nlinks 0
  paths : d.routes.Band 0 count 36047

theorem Verified.onto (h : d.Verified) : Function.Surjective (label ∘ d.param) :=
  cover (d:=d) h.tree.all.1 h.links.all.1 h.paths.all.1

theorem Verified.size (h : d.Verified) : Nat.card d.Leaves = 36047 :=
  (leaves_card _).trans h.paths.all.2

theorem Verified.bound (h : d.Verified) : profileCount [4,3,1,1,1,1] ≤ 52719 := by
  have he := Nat.card_le_card_of_surjective _ h.onto
  rw [h.size] at he
  rw [sum_431111,Chain.fall43]
  exact Nat.add_le_add_left he _

theorem Verified.eq_iff (h : d.Verified) :
    profileCount [4,3,1,1,1,1] = 52719 ↔ Function.Injective (label ∘ d.param) := by
  rw [reduce_431111 Chain.fall43]
  constructor
  · intro he
    exact ((Nat.bijective_iff_surjective_and_card _).mpr ⟨h.onto,h.size.trans he.symm⟩).1
  intro hi
  exact (Nat.card_eq_of_bijective _ ⟨hi,h.onto⟩).symm.trans h.size

theorem Verified.exact_count (h : d.Verified) {A : Type} (f : Param → A)
    (hi : Function.Injective (f ∘ d.param))
    (hb : ∀ u v, HoldB u v → f u = f v)
    (hz : ∀ u v, HoldZH u v → f u = f v) :
    profileCount [4,3,1,1,1,1] = 52719 :=
  h.eq_iff.mpr (fun _ _ he => hi (distinct_by hb hz he))

#print axioms Verified.bound
#print axioms Verified.exact_count
end Forest.Tables
end Gruppen2048.Flat.V
