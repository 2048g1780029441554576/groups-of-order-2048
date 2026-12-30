module

public import Gruppen2048.LayerRootRowSwitchBalance

/-! A coordinate proof and an independent price can be used in the same catalogue. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold

namespace Space.Index

open Third Third.Pairing Third.Wide Third.Support Orb Project

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 1200000

variable {h : ℕ} {A : Datum 3 4 h} {ws : List ℕ} {gs : List Root.PQ}
  {xs : List Row} {ms : List Mark} {ps : List (Orb.Pack 3)} {ts : List Ticket} {v : ℕ}
  (b : Index A ws gs xs)

def Settled (hl : Linked gs xs ps ms) (ts : List Ticket) : Prop :=
  ∀ i, Nonempty (Balance (b.mark i) ts (i.cast hl.rows))

theorem sameOrder (ha : Exhausts gs A.s) (hl : Linked gs xs ps ms) (i : Fin xs.length) :
    Nat.card (Switch.Mark.H (b.mark i)) = (ms.get (i.cast hl.rows)).order := by
  have hh := hl.check i
  simp only [linkTest,Bool.and_eq_true,beq_iff_eq] at hh
  exact (b.order ha i).trans hh.1.2

theorem sameKey (hl : Linked gs xs ps ms) (i : Fin xs.length) :
    (b.mark i).val = interpret A (ms.get (i.cast hl.rows)).key := by
  have hh := hl.check i
  simp only [linkTest,Bool.and_eq_true,beq_iff_eq] at hh
  rw [← hh.1.1.1]
  rfl

theorem piece (ha : Exhausts gs A.s) (hl : Linked gs xs ps ms) (hf : factors ms = true)
    (ht : Confirmed ms ts) (hd : Shaped ts) (hc : Checked ms v) (i : Fin xs.length) :
    Nonempty (Balance (b.mark i) ts (i.cast hl.rows)) ↔
      (b.mark i).value 3 = (ms.get (i.cast hl.rows)).points / (ms.get (i.cast hl.rows)).divisor :=
  balance_price _ ht hd hc hf _ (b.sameOrder ha hl i)

theorem by_mark (ha : Exhausts gs A.s) (hl : Linked gs xs ps ms) (hf : factors ms = true)
    (ht : Confirmed ms ts) (hd : Shaped ts) (hc : Checked ms v) (hs : b.Settled hl ts) :
    (∑ i, (b.mark i).points 3 / (xs.get i).order) = total ms := by
  rw [total,list_sum_fin]
  refine Fintype.sum_equiv (finCongr hl.rows) _ _ fun i => ?_
  rw [← b.order ha i]
  exact (b.piece ha hl hf ht hd hc i).mp (hs i)

#print axioms sameOrder
#print axioms sameKey
#print axioms piece
#print axioms by_mark

end Space.Index

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold
