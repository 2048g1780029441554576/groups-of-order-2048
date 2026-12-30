module

public import Gruppen2048.LayerRootRowSwitchVisible
public import Gruppen2048.LayerRootRowSwitchSlice
public import Gruppen2048.LayerWeights

/-! Only the unrestricted ambient affine system contributes points to each trial. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold

namespace Project

open Third
open scoped Classical

variable {ts us : List Ticket} {ms : List Mark}

structure Shaped (ts : List Ticket) : Prop where
  cuts : CutData ts
  sizes : ts.all visible = true

theorem Shaped.append (ht : Shaped ts) (hu : Shaped us) : Shaped (ts ++ us) :=
  ⟨ht.cuts.append hu.cuts,by rw [List.all_append,ht.sizes,hu.sizes]; rfl⟩

theorem Shaped.subset (ht : Shaped ts) (h : us ⊆ ts) : Shaped us :=
  ⟨fun _ hu => ht.cuts _ (h hu),List.all_eq_true.mpr fun _ hu =>
    List.all_eq_true.mp ht.sizes _ (h hu)⟩

theorem Shaped.part (ht : Shaped ts) (i : Fin ms.length)
    (j : Fin (ms.get i).classes.length) : Shaped (chunk ts i j) :=
  ht.subset (fun _ hx => List.mem_of_mem_drop (List.mem_of_mem_take hx))

abbrev Inputs (ts : List Ticket) := Σ i : Fin ts.length, Active (ts.get i)

instance finiteActive (t : Ticket) : Finite (Active t) := by
  cases t <;> unfold Active <;> infer_instance

theorem Shaped.count (ht : Shaped ts) (hg : ts.all Ticket.good = true) :
    Nat.card (Inputs ts) = (ts.map Ticket.amount).sum := by
  rw [Inputs,Nat.card_sigma,list_sum_fin]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := ts.get_mem i
  exact active_card (List.all_eq_true.mp hg _ hi)
    (List.all_eq_true.mp ht.sizes _ hi) (ht.cuts _ hi).choose_spec

theorem Shaped.countClass (ht : Shaped ts) (hc : Confirmed ms ts)
    (i : Fin ms.length) (j : Fin (ms.get i).classes.length) :
    Nat.card (Inputs (chunk ts i j)) = ((chunk ts i j).map Ticket.amount).sum := by
  refine (ht.part i j).count (List.all_eq_true.mpr fun t hx => ?_)
  exact List.all_eq_true.mp hc.checks t (List.mem_of_mem_drop (List.mem_of_mem_take hx))

#print axioms Shaped.append
#print axioms Shaped.count
#print axioms Shaped.countClass

end Project

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold
