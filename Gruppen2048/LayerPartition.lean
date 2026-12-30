module

public import Gruppen2048.LayerRank

/-! Die einzelnen affinen Rangaufgaben summieren sich zur exakten
Fixpunktzahl auf der markierten Faser. Es genügt eine beliebige
vollständige und getrennte Liste unterer Klassen. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Start

open Third

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k} (o : Start r)

abbrev Cells := ↥(Set.range o.cell)

noncomputable def indexOf (x : Lower r) : o.Cells := ⟨o.cell x,x,rfl⟩

noncomputable def projectCell (z : Points r) := o.indexOf (o.class_onto z).choose.1

theorem projectCell_eq (z : Points r) (x : Lower r) :
    o.projectCell z = o.indexOf x ↔ z ∈ o.cell x := by
  obtain ⟨y,hy⟩ : ∃ y : Data r, o.projectCell z = o.indexOf y.1 ∧ o.classOf y = z :=
    ⟨_,rfl,(o.class_onto z).choose_spec⟩
  rw [hy.1,Subtype.ext_iff]
  change o.cell y.1 = o.cell x ↔ _
  constructor
  · intro he
    rw [← he]
    exact ⟨y.2,hy.2⟩
  · rintro ⟨p,hp⟩
    exact o.cell_eq (p := y.2) (hy.2.trans hp.symm)

theorem fixed_sum (P : Sym r) {I : Type} [Fintype I] (v : I → Lower r)
    (hv : Function.Bijective (fun i => o.indexOf (v i))) :
    Nat.card (MulAction.fixedBy (Points r) P) = ∑ i, o.pointsFixed (v i) P := by
  apply card_total_reps (fun z : MulAction.fixedBy (Points r) P => o.projectCell z.val)
    (fun i => o.indexOf (v i)) hv
  intro i
  apply Nat.card_congr
  exact {
    toFun := fun z => ⟨z.val.val,(o.projectCell_eq _ _).mp z.property,z.val.property⟩
    invFun := fun z => ⟨⟨z.val,z.property.2⟩,(o.projectCell_eq _ _).mpr z.property.1⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

noncomputable def reprCell (c : o.Cells) := c.property.choose

theorem fixed_total (P : Sym r) [Fintype o.Cells] :
    Nat.card (MulAction.fixedBy (Points r) P) = ∑ c : o.Cells, o.pointsFixed (o.reprCell c) P := by
  apply o.fixed_sum P o.reprCell
  have he : (fun c : o.Cells => o.indexOf (o.reprCell c)) = id :=
    funext fun c => Subtype.ext c.property.choose_spec
  rw [he]
  exact Function.bijective_id

#print axioms fixed_total

end Gruppen2048.Binary.Fourth.Layer.Start
