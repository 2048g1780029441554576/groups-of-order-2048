module

public import Gruppen2048.LayerPartition

/-! Die Perioden einer oberen Klasse und alle ihre Übergangstests
werden über ein einziges Paar von Eltern und den Raum J beschrieben. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Layers Third.Layers.Model

variable {d e h k : ℕ}

def Test (p q : Fourth.Label d e h k) (P : First d) (x y : Pair d → Vec k) : Prop :=
  ∃ (i : Parent p ≃* Parent q) (U : V k ≃* V k) (a : Third.Carrier p.1.1.S → Vec k),
    (∀ w, (i w).val.1 = P w.val.1) ∧ Mixed (gap p.2.val q.2.val i U) a ∧
    errorColumns (gap p.2.val q.2.val i U) a +
      (changeColumns 1 (lin U) x - changeColumns P.symm 1 y) ∈
        J p.1.1.s P (read q).T (read q).C

theorem test_iff (p q : Fourth.Label d e h k) (P : First d) (x y : Pair d → Vec k) :
    Step (addLabel p x) (addLabel q y) P ↔ Test p q P x y :=
  (step_gap _ _ _).trans (step_top p q P x y)

theorem identity_test (p : Fourth.Label d e h k) (l : Pair d → Vec k)
    (hl : l ∈ J p.1.1.s 1 (read p).T (read p).C) : Test p p 1 l 0 := by
  let i := MulEquiv.refl (Parent p)
  let U := MulEquiv.refl (V k)
  have he (x y) : gap p.2.val p.2.val i U x y = 0 := sub_self _
  have hr (x y) : residual (gap p.2.val p.2.val i U) 0 x y = 0 := by
    simp [residual,adjust,sectionChange,he]
  have hm : Mixed (gap p.2.val p.2.val i U) 0 := ⟨rfl,fun _ _ => hr _ _,fun _ _ => hr _ _⟩
  have hc : Central (gap p.2.val p.2.val i U) :=
    Central.difference p.2.property.1 p.2.property.1 U i
  have hz : errorColumns (gap p.2.val p.2.val i U) 0 = 0 := by
    apply diag_injective
    funext x
    rw [hm.error_diag hc,diag_zero]
    exact hr _ _
  refine ⟨i,U,0,fun _ => rfl,hm,?_⟩
  rw [hz,zero_add,show changeColumns 1 (lin U) l = l from top_one l,
    show changeColumns (1 : First d).symm 1 (0 : Pair d → Vec k) = 0 from
      changeColumns_refl _,sub_zero]
  exact hl

namespace Start

variable {A : Datum d e h} {r : Next A k} (o : Start r) (x y : Lower r)

theorem raw_zero (p : Pair d → Vec k) :
    (o.raw (x,p)).val = addLabel (o.raw (x,0)).val p := by
  simpa only [zero_add] using o.raw_shift x 0 p

theorem move_iff (P : Sym r) (p q : Pair d → Vec k) :
    P • o.classOf (x,p) = o.classOf (y,q) ↔
      Test (o.raw (x,0)).val (o.raw (y,0)).val P.val p q := by
  rw [classOf,classOf,smul_iff,o.raw_zero x p,o.raw_zero y q,test_iff]

theorem period_iff (l : Pair d → Vec k) :
    l ∈ o.periods x ↔ Test (o.raw (x,0)).val (o.raw (x,0)).val 1 l 0 := by
  rw [o.mem_periods,← one_smul (Sym r) (o.classOf (x,l))]
  exact o.move_iff x x 1 l 0

theorem J_le_periods : J A.s 1 r.T r.C ≤ o.periods x := by
  intro l hl
  apply (o.period_iff x l).mpr
  apply identity_test
  have he : read (o.raw (x,0)).val = r := (make_factor (o.valid (x,0))).choose_spec.1
  rw [he]
  exact hl

#print axioms move_iff
#print axioms J_le_periods

end Start
end Gruppen2048.Binary.Fourth.Layer
