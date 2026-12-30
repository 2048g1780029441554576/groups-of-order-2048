module

public import Gruppen2048.LayerRootRowSwitchPartition
public import Gruppen2048.LayerRootRowSwitchUse6625
public import Gruppen2048.LayerRootRowSwitchFinish

/-! All prices except the one already independently verified in frame 6625. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold

namespace Space

open Third Third.Pairing Third.Wide Third.Support Orb Project

set_option Elab.async false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace Index

variable {h : ℕ} {A : Datum 3 4 h} {ws : List ℕ} {gs : List Root.PQ}
  {xs : List Row} {ms : List Mark} {ps : List (Orb.Pack 3)}
  (b : Index A ws gs xs)

def Price (hl : Linked gs xs ps ms) (i : Fin xs.length) : Prop :=
  (b.mark i).value 3 = (ms.get (i.cast hl.rows)).points / (ms.get (i.cast hl.rows)).divisor

theorem paid (ha : Exhausts gs A.s) (hl : Linked gs xs ps ms)
    (hp : ∀ i, b.Price hl i) :
    (∑ i, (b.mark i).points 3 / (xs.get i).order) = total ms := by
  rw [total,list_sum_fin]
  refine Fintype.sum_equiv (finCongr hl.rows) _ _ fun i => ?_
  rw [← b.order ha i]
  exact hp i

end Index

namespace Pilot6625

open RawRows.F6625

theorem pilot_price (i : Fin E8.items.length) (hi : i.val = 155) :
    E8.witness.Price E8.attached i := by
  have he : Amount8.marks.get (i.cast E8.attached.rows) = data := by
    have hr := recorded
    rw [← hi, List.getElem?_eq_getElem (i.isLt.trans_eq E8.attached.rows)] at hr
    exact Option.some.inj hr
  have hm : E8.witness.mark i = fromFrame frame :=
    Subtype.ext ((E8.witness.sameKey E8.attached i).trans (by rw [he]; exact label.symm))
  have hp := checked.amount
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at hp
  rw [Index.Price,hm,he]
  exact genuine.1.trans hp.symm

theorem fill (h : ∀ i : Fin E8.items.length, i.val ≠ 155 → E8.witness.Price E8.attached i) :
    ∀ i, E8.witness.Price E8.attached i := by
  intro i
  by_cases hi : i.val = 155
  · exact pilot_price i hi
  · exact h i hi

end Pilot6625

structure Valuations : Prop where
  part0 : ∀ i, E0.witness.Price E0.attached i
  part1 : ∀ i, E1.witness.Price E1.attached i
  part2 : ∀ i, E2.witness.Price E2.attached i
  part3 : ∀ i, E3.witness.Price E3.attached i
  part4 : ∀ i, E4.witness.Price E4.attached i
  part5 : ∀ i, E5.witness.Price E5.attached i
  part6 : ∀ i, E6.witness.Price E6.attached i
  part7 : ∀ i, E7.witness.Price E7.attached i
  part8 : ∀ i : Fin E8.items.length, i.val ≠ 155 → E8.witness.Price E8.attached i
  part9 : ∀ i, E9.witness.Price E9.attached i
  part10 : ∀ i, E10.witness.Price E10.attached i
  part11 : ∀ i, E11.witness.Price E11.attached i
  part12 : ∀ i, E12.witness.Price E12.attached i
  part13 : ∀ i, E13.witness.Price E13.attached i
  part14 : ∀ i, E14.witness.Price E14.attached i

theorem by_price (h : Valuations) : profileCount [3,4,3,1] = 3405164 :=
  profile.trans (Eq.trans (addAmounts
    E0.fee E1.fee E2.fee E3.fee E4.fee E5.fee E6.fee E7.fee E8.fee E9.fee E10.fee E11.fee E12.fee E13.fee E14.fee
    Amount0.marks Amount1.marks Amount2.marks Amount3.marks Amount4.marks Amount5.marks Amount6.marks Amount7.marks Amount8.marks Amount9.marks Amount10.marks Amount11.marks Amount12.marks Amount13.marks Amount14.marks
    (E0.witness.paid E0.full E0.attached h.part0)
    (E1.witness.paid E1.full E1.attached h.part1)
    (E2.witness.paid E2.full E2.attached h.part2)
    (E3.witness.paid E3.full E3.attached h.part3)
    (E4.witness.paid E4.full E4.attached h.part4)
    (E5.witness.paid E5.full E5.attached h.part5)
    (E6.witness.paid E6.full E6.attached h.part6)
    (E7.witness.paid E7.full E7.attached h.part7)
    (E8.witness.paid E8.full E8.attached (Pilot6625.fill h.part8))
    (E9.witness.paid E9.full E9.attached h.part9)
    (E10.witness.paid E10.full E10.attached h.part10)
    (E11.witness.paid E11.full E11.attached h.part11)
    (E12.witness.paid E12.full E12.attached h.part12)
    (E13.witness.paid E13.full E13.attached h.part13)
    (E14.witness.paid E14.full E14.attached h.part14)) Amounts.amounts)

#print axioms Index.paid
#print axioms Pilot6625.pilot_price
#print axioms by_price

end Space

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold
