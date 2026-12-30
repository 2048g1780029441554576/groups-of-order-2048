module

public import Gruppen2048.LayerRootRowSwitchActual
public import Gruppen2048.LayerRootRowSwitchAssignment

/-! The fifteen surjections and the size of their joint target. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold

namespace Space

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

structure Distribution : Prop where
  part0 : E0.witness.Assigned Catalogue.book0
  part1 : E1.witness.Assigned Catalogue.book1
  part2 : E2.witness.Assigned Catalogue.book2
  part3 : E3.witness.Assigned Catalogue.book3
  part4 : E4.witness.Assigned Catalogue.book4
  part5 : E5.witness.Assigned Catalogue.book5
  part6 : E6.witness.Assigned Catalogue.book6
  part7 : E7.witness.Assigned Catalogue.book7
  part8 : E8.witness.Assigned Catalogue.book8
  part9 : E9.witness.Assigned Catalogue.book9
  part10 : E10.witness.Assigned Catalogue.book10
  part11 : E11.witness.Assigned Catalogue.book11
  part12 : E12.witness.Assigned Catalogue.book12
  part13 : E13.witness.Assigned Catalogue.book13
  part14 : E14.witness.Assigned Catalogue.book14

theorem distribution : Distribution :=
  ⟨E0.witness.assigned Catalogue.book0 (by decide +kernel) E0.full Catalogue.index0.symm,
    E1.witness.assigned Catalogue.book1 (by decide +kernel) E1.full Catalogue.index1.symm,
    E2.witness.assigned Catalogue.book2 (by decide +kernel) E2.full Catalogue.index2.symm,
    E3.witness.assigned Catalogue.book3 (by decide +kernel) E3.full Catalogue.index3.symm,
    E4.witness.assigned Catalogue.book4 (by decide +kernel) E4.full Catalogue.index4.symm,
    E5.witness.assigned Catalogue.book5 (by decide +kernel) E5.full Catalogue.index5.symm,
    E6.witness.assigned Catalogue.book6 (by decide +kernel) E6.full Catalogue.index6.symm,
    E7.witness.assigned Catalogue.book7 (by decide +kernel) E7.full Catalogue.index7.symm,
    E8.witness.assigned Catalogue.book8 (by decide +kernel) E8.full Catalogue.index8.symm,
    E9.witness.assigned Catalogue.book9 (by decide +kernel) E9.full Catalogue.index9.symm,
    E10.witness.assigned Catalogue.book10 (by decide +kernel) E10.full Catalogue.index10.symm,
    E11.witness.assigned Catalogue.book11 (by decide +kernel) E11.full Catalogue.index11.symm,
    E12.witness.assigned Catalogue.book12 (by decide +kernel) E12.full Catalogue.index12.symm,
    E13.witness.assigned Catalogue.book13 (by decide +kernel) E13.full Catalogue.index13.symm,
    E14.witness.assigned Catalogue.book14 (by decide +kernel) E14.full Catalogue.index14.symm⟩

def markCounts := [E0.items.length,
  E1.items.length,
  E2.items.length,
  E3.items.length,
  E4.items.length,
  E5.items.length,
  E6.items.length,
  E7.items.length,
  E8.items.length,
  E9.items.length,
  E10.items.length,
  E11.items.length,
  E12.items.length,
  E13.items.length,
  E14.items.length]

theorem mark_count : markCounts.sum = 4042 := by
  unfold markCounts
  rw [E0.size,E1.size,E2.size,E3.size,E4.size,E5.size,E6.size,E7.size,E8.size,E9.size,E10.size,E11.size,E12.size,E13.size,E14.size]
  rfl

theorem sizes : Catalogue.books.map Book.index = List.finRange 15 ∧
    (Catalogue.books.map Book.n).sum = 41870 ∧ markCounts.sum = 4042 :=
  ⟨Catalogue.allParents,Catalogue.frames,mark_count⟩

#print axioms distribution
#print axioms sizes

end Space

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold
