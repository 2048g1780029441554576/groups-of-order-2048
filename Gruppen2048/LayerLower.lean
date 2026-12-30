module

public import Gruppen2048.LayerMotionTest

/-! Rein geometrische Realisierung aller gemeinsamen Scherspalten
auf der markierten Faser, auch für mehrdimensionale oberste Schicht. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Layers FactorModel

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

theorem over_one {a : Frame d e h k} (p q : Raw a) :
    Step p.val q.val 1 ↔ ∃ i : Parent p.val ≃* Parent q.val,
      (∀ u, (i u).val.1 = u.val.1) ∧ Exact (fun u v =>
        (p.val.2.val u v).toAdd - (q.val.2.val (i u) (i v)).toAdd) := by
  constructor
  · rintro ⟨i,U,j,hi,hj⟩
    have hu := (OnTop.one a).unique (top_induced p.property q.property hi hj)
    subst U
    exact ⟨i,hi,(exact_difference (f := p.val.2.val) (g := q.val.2.val) (MulEquiv.refl _) i).mpr
      ⟨_,cochainOfIso_spec hj⟩⟩
  · rintro ⟨i,hi,he⟩
    exact (step_gap _ _ _).mpr ⟨i,MulEquiv.refl _,hi,he⟩

namespace Start

variable (o : Start r) (x y : Lower r)

theorem shift_equiv (p : Pair d → Vec k) :
    o.classOf (x,0) = o.classOf (y,p) ↔
      ∃ i : o.GroupAt x ≃* o.GroupAt y, (∀ u, (i u).val.1 = u.val.1) ∧
        Exact (fun u v => o.cocycle (x,0) u v - o.cocycle (y,0) (i u) (i v) -
          bil p u.val.1 v.val.1) := by
  rw [classOf,classOf,point_eq,over_one]
  change (∃ i : o.GroupAt x ≃* o.GroupAt y, (∀ u, (i u).val.1 = u.val.1) ∧
    Exact (fun u v => additive (A := A) (g := o.g+x.val.1) (o.raw (x,0)).val.2 u v -
      additive (A := A) (g := o.g+y.val.1) (o.raw (y,p)).val.2 (i u) (i v))) ↔ _
  rw [o.raw_eq (x,0),o.raw_eq (y,p)]
  refine exists_congr fun i => and_congr_right fun hi => ?_
  apply Iff.of_eq
  apply congrArg Exact
  funext u v
  have he : o.cocycle (y,p) (i u) (i v) = o.cocycle (y,0) (i u) (i v) +
      bil p (i u).val.1 (i v).val.1 := o.top_add (y,0) p _ _
  rw [he,hi,hi,sub_sub]

theorem same_cell :
    o.cell x = o.cell y ↔
      ∃ i : o.GroupAt x ≃* o.GroupAt y, (∀ u, (i u).val.1 = u.val.1) ∧ o.Liftable x y i := by
  constructor
  · intro he
    have hh : o.classOf (x,0) ∈ o.cell y := by rw [← he]; exact ⟨0,rfl⟩
    obtain ⟨p,hp⟩ := hh
    obtain ⟨i,hi,h⟩ := (o.shift_equiv x y p).mp hp.symm
    exact ⟨i,hi,p,h⟩
  · rintro ⟨i,hi,p,h⟩
    exact o.cell_eq ((o.shift_equiv x y p).mpr ⟨i,hi,h⟩)

theorem move_cell (p : Params d e h k) : o.cell (moveLower x p) = o.cell x := by
  rcases p with ⟨a,b,z⟩
  let y := moveLower x (a,b,z)
  have hg : y.val.1 = x.val.1 + motionMap A.s A.S A.B (b,a) := rfl
  have hh : o.g + y.val.1 = o.g + x.val.1 + motionMap A.s A.S A.B (b,a) := by
    rw [hg,add_assoc]
  obtain ⟨i,w,hi,hw⟩ := prescribed a A b _ _ hh
  refine (o.same_cell y x).mpr ⟨i,fun u => ?_,(o.liftable_matrix y x hi hw hg).mpr ⟨z,rfl⟩⟩
  exact congrArg Prod.snd (hi.down u)

#print axioms same_cell
#print axioms move_cell

end Start
end Gruppen2048.Binary.Fourth.Layer
