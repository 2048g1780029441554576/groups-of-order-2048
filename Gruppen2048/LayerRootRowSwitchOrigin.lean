module

public import Gruppen2048.LayerRootRowSwitchScale
public import Gruppen2048.LayerRootRowSwitchSlice

/-! Isolate the comparison with the actual independent rows of each mark. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold

namespace Space

open Third Third.Pairing Third.Wide Third.Support Orb Project

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 1200000

variable {h : ℕ} {A : Datum 3 4 h} {ws : List ℕ} {gs : List Root.PQ}
  {xs : List Row} {ms : List Mark} {ps : List (Orb.Pack 3)} {ts : List Ticket} {v : ℕ}

theorem CheckedRow (hc : Checked ms v) (i : Fin ms.length) :
    1 ≤ (ms.get i).rank ∧ ∀ c ∈ (ms.get i).classes, c.valid (ms.get i).extra = true := by
  obtain ⟨_,ht⟩ := hc.valid _ (ms.get_mem i)
  simp only [Mark.test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ht
  exact ⟨ht.1.1.1.1,ht.1.2⟩

namespace Index

variable (b : Index A ws gs xs)

theorem aligned (hl : Linked gs xs ps ms) (i : Fin xs.length) :
    Module.finrank F (b.mark i).val.core = (ms.get (i.cast hl.rows)).rank ∧
    (ms.get (i.cast hl.rows)).classes.map line = (ps.get (i.cast hl.packs)).lines := by
  have ht := hl.check i
  simp only [linkTest,Bool.and_eq_true,beq_iff_eq] at ht
  exact ⟨(b.finrank i).trans ht.1.1.2,ht.2⟩

theorem member (ha : Exhausts gs A.s) (hl : Linked gs xs ps ms) (i : Fin xs.length) :
    ∀ c ∈ (ms.get (i.cast hl.rows)).classes, Orb.mat 3 (decode c.rep) ∈ Motion.group (b.mark i) := by
  intro c hc
  have hv := b.classes ha i (hl.classes i)
  rw [← (b.aligned hl i).2] at hv
  exact (hv.mem (line c) (List.mem_map_of_mem hc)).1

def Origin (hl : Linked gs xs ps ms) (ts : List Ticket) : Prop :=
  ∀ i : Fin xs.length, ∀ j : Fin (ms.get (i.cast hl.rows)).classes.length,
    let m := ms.get (i.cast hl.rows)
    let c := m.classes.get j
    let P := Orb.mat 3 (decode c.rep)
    ∀ hp : P ∈ Motion.group (b.mark i),
    ∀ hw : m.extra + Module.finrank F (b.mark i).val.core = 3,
      ((chunk ts (i.cast hl.rows) j).map Ticket.amount).sum =
        2^(m.shearBits+m.extra) * raw (b.mark i) ⟨P,hp⟩ hw

theorem of_blocks (ha : Exhausts gs A.s) (hl : Linked gs xs ps ms) (hc : Checked ms v)
    (ht : Confirmed ms ts) (ho : b.Origin hl ts) : b.Required hl := by
  intro i
  have hr := (b.aligned hl i).1
  refine scale _ _ hr (CheckedRow hc _).1 (hr.symm.trans_le (b.small i)) (b.member ha hl i) ?_
  intro c hmem hw
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hmem
  exact (ht.classAmounts _ j).trans (ho i j (b.member ha hl i _ hmem) hw)

end Index

#print axioms CheckedRow
#print axioms Index.aligned
#print axioms Index.member
#print axioms Index.of_blocks

end Space

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold
