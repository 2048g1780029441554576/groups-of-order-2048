module

public import Gruppen2048.LayerRootRowSwitchSheet

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space

open Third Third.Pairing Third.Wide Third.Support Orb Switch

set_option Elab.async false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def Rated (ms : List Mark) (vs : List ℕ) :=
  List.Forall₂ (fun m v => m.points / m.divisor = v) ms vs

variable {ms ns : List Mark} {vs us : List ℕ}

theorem Rated.nil : Rated [] [] := List.Forall₂.nil

theorem Rated.cons {m : Mark} {v : ℕ} (ht : m.test v = true) (hs : Rated ms vs) :
    Rated (m :: ms) (v :: vs) := by
  obtain ⟨hd,_,he⟩ := Mark.correct ht
  exact List.Forall₂.cons (show m.points / m.divisor = v by
    rw [he,Nat.mul_div_cancel_left _ hd]) hs

theorem Rated.join (h : Rated ms vs) (g : Rated ns us) : Rated (ms ++ ns) (vs ++ us) :=
  List.rel_append h g

namespace Index

variable {h n : ℕ} {A : Datum 3 4 h} {ws : List ℕ} {gs : List Root.PQ}
  {xs : List Row} {ps : List (Orb.Pack 3)} {cs : List Credit}
  {b : Index A ws gs xs} {a : Fin n → Frame 3 4 3 1}

theorem Sheet.prices (s : b.Sheet a cs) (ha : Root.Block a A.s)
    (hg : Exhausts gs A.s) (hl : Linked gs xs ps ms)
    (hr : Rated ms vs)
    (hv : ∀ i : Fin vs.length, tally cs i.val = vs.get i) :
    ∀ i, b.Price hl i := by
  obtain ⟨j,hj⟩ := b.catalog ha hg.all
  intro i
  have hn := hl.rows.trans (List.Forall₂.length_eq hr)
  exact (s.amount hj i).trans ((hv (i.cast hn)).trans
    (List.Forall₂.get hr (i.isLt.trans_eq hl.rows) (i.isLt.trans_eq hn)).symm)

theorem Sheet.fee (s : b.Sheet a cs) (ha : Root.Block a A.s)
    (hg : Exhausts gs A.s) (hl : Linked gs xs ps ms)
    (hr : Rated ms vs)
    (hv : ∀ i : Fin vs.length, tally cs i.val = vs.get i)
    {v : ℕ} (hc : Checked ms v) :
    (∑ i, (b.mark i).points 3 / (xs.get i).order) = v :=
  (b.paid hg hl (s.prices ha hg hl hr hv)).trans hc.amount

end Index

#print axioms Rated.cons
#print axioms Rated.join
#print axioms Index.Sheet.prices
#print axioms Index.Sheet.fee

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space
