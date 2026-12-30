module

public import Gruppen2048.LayerRestMap

/-! Bestimmung der unteren Fixklassen aus dem linearen Quotienten
und einem einzigen Transporttest pro Vertreter. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Start

open Third

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k} (o : Start r) (P : Sym r)

attribute [local instance] lowerGroup

noncomputable def takeLower (q : LowerQuot r) : Lower r :=
  Function.surjInv (LinearMap.range (lowerMap r)).mkQ_surjective q

theorem lower_spec (q : LowerQuot r) :
    (LinearMap.range (lowerMap r)).mkQ (takeLower q) = q :=
  Function.surjInv_eq _ _

def Preserved (x : Lower r) : Prop :=
  ∃ p, Test (o.raw (x,0)).val (o.raw (x,0)).val P.val 0 p

abbrev Stable := {q : LowerQuot r // o.Preserved P (takeLower q)}

theorem preserved_iff (x : Lower r) :
    o.Preserved P x ↔ P • o.classOf (x,0) ∈ o.cell x := by
  unfold Preserved
  simp only [← o.move_iff x x P]
  exact exists_congr fun _ => eq_comm

noncomputable def stableRep (s : o.Stable P) := takeLower s.val

noncomputable def displacement (s : o.Stable P) := s.property.choose

theorem displacement_spec (s : o.Stable P) :
    P • o.classOf (o.stableRep P s,0) = o.classOf (o.stableRep P s,o.displacement P s) :=
  (o.move_iff _ _ P _ _).mpr s.property.choose_spec

theorem stable_separated :
    Function.Injective (fun s => o.indexOf (o.stableRep P s)) :=
  (o.lower_bijective takeLower lower_spec).1.comp Subtype.val_injective

theorem stable_complete (z : Points r) (hz : P • z = z) :
    ∃ s, z ∈ o.cell (o.stableRep P s) := by
  obtain ⟨⟨x,l⟩,rfl⟩ := o.class_onto z
  let q := (LinearMap.range (lowerMap r)).mkQ x
  have he : o.cell (takeLower q) = o.cell x :=
    congrArg Subtype.val ((o.index_iff _ _).mpr (lower_spec q))
  have hm : o.classOf (x,l) ∈ o.cell (takeLower q) := by rw [he]; exact ⟨_,rfl⟩
  obtain ⟨p,hp⟩ := hm
  rw [← hp] at hz
  obtain ⟨U,ht⟩ := onTop_exists P
  have hh := o.affine P ht hz (-p)
  rw [add_neg_cancel] at hh
  exact ⟨⟨q,(o.preserved_iff P _).mpr ⟨_,hh.symm⟩⟩,p,hp⟩

#print axioms stable_complete
#print axioms stable_separated

end Gruppen2048.Binary.Fourth.Layer.Start
