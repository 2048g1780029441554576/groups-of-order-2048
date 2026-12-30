module

public import Gruppen2048.LayerRootRowSwitchEntry
public import Gruppen2048.LayerRootRowSwitchValuations

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space

open Third Third.Pairing Third.Wide Third.Support Orb Switch

set_option Elab.async false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace Index

variable {h n t : ℕ} {A : Datum 3 4 h} {ws : List ℕ} {gs : List Root.PQ}
  {xs : List Row} {ms : List Mark} {ps : List (Orb.Pack 3)}
  {a : Fin n → Frame 3 4 3 1} {a' : Fin t → Frame 3 4 3 1}
  {cs ds : List Credit} {b : Index A ws gs xs}

def Sheet (b : Index A ws gs xs) (a : Fin n → Frame 3 4 3 1) (cs : List Credit) :=
  List.Forall₂ b.Entry (List.ofFn a) cs

theorem Sheet.make (hn : n = cs.length)
    (hx : ∀ i, b.Entry (a i) (cs.get (i.cast hn))) : b.Sheet a cs := by
  refine List.forall₂_of_length_eq_of_get (List.length_ofFn.trans hn) ?_
  intro i hi hj
  simpa using hx ⟨i,hj.trans_eq hn.symm⟩

theorem Sheet.join (ha : b.Sheet a cs) (hb : b.Sheet a' ds) :
    b.Sheet (Fin.append a a') (cs ++ ds) := by
  unfold Sheet
  rw [List.ofFn_fin_append]
  exact List.rel_append ha hb

def tally (cs : List Credit) (k : ℕ) :=
  (cs.map fun c => if c.1 = k then c.2 else 0).sum

theorem Sheet.amount (h : b.Sheet a cs) {j : Fin n → Fin xs.length}
    (hc : Catalog a b.mark j) (k : Fin xs.length) :
    (b.mark k).value 3 = tally cs k.val := by
  have hn : n = cs.length := List.length_ofFn.symm.trans (List.Forall₂.length_eq h)
  have he (i : Fin n) : b.Entry (a i) (cs.get (i.cast hn)) := by
    have hh := List.Forall₂.get h (i.isLt.trans_eq List.length_ofFn.symm) (i.isLt.trans_eq hn)
    simpa using hh
  rw [hc.mark_sum,tally,list_sum_fin]
  let s := Finset.univ.filter fun i => j i = k
  have hsum : ∑ i ∈ s, Tall.fee (a i) = ∑ i : {i // j i = k}, Tall.fee (a i.val) :=
    Finset.sum_subtype s (fun i => by simp [s]) (fun i => Tall.fee (a i))
  refine Eq.trans ?_ (hsum.symm.trans ?_)
  · exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  · unfold s
    rw [Finset.sum_filter]
    refine Fintype.sum_equiv (finCongr hn) _ _ fun i => ?_
    obtain ⟨hv,r,hr,U,hU⟩ := he i
    change (if j i = k then Tall.fee (a i) else 0) =
      if (cs.get (i.cast hn)).1 = k.val then (cs.get (i.cast hn)).2 else 0
    simp only [hv,← hr,hc.belongs r i U hU,Fin.ext_iff]

#print axioms Sheet.make
#print axioms Sheet.join
#print axioms Sheet.amount

end Index

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space
