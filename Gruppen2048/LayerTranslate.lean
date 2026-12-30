module

public import Gruppen2048.LayerTopMotion

/-! Die Translation wirkt auf Faktoren mit festem Elternteil. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Layers Third.Layers.Model FactorModel

variable {d e h k : ℕ} {a : Frame d e h k}

noncomputable def addLabel (p : Fourth.Label d e h k) (l : Pair d → Vec k) : Fourth.Label d e h k :=
  ⟨p.1,shift p.2.val l,shift_law p.2.property.1 l,(shift_full _ _).mpr p.2.property.2⟩

theorem step_gap (p q : Fourth.Label d e h k) (P : First d) :
    Step p q P ↔ ∃ (i : Parent p ≃* Parent q) (U : V k ≃* V k),
      (∀ w, (i w).val.1 = P w.val.1) ∧ Exact (gap p.2.val q.2.val i U) := by
  rw [step_iff_cochain]
  constructor
  · rintro ⟨i,U,b,hi,hb⟩
    exact ⟨i,U,hi,(exact_difference U i).mpr ⟨b,hb⟩⟩
  · rintro ⟨i,U,hi,he⟩
    obtain ⟨b,hb⟩ := (exact_difference (f := p.2.val) (g := q.2.val) U i).mp he
    exact ⟨i,U,b,hi,hb⟩

theorem Step.addLabel {p q : Fourth.Label d e h k} {P : First d} {U : V k ≃* V k}
    (hs : Step p q P) (hp : base p = a) (hq : base q = a)
    (ht : OnTop a P U) (l : Pair d → Vec k) :
    Step (addLabel p l) (addLabel q (topLinear P U l)) P := by
  obtain ⟨i,U',j,hi,hj⟩ := hs
  have hu := ht.unique (top_induced hp hq hi hj)
  subst U'
  have he := (exact_difference (f := p.2.val) (g := q.2.val) U i).mpr
    ⟨_,cochainOfIso_spec hj⟩
  obtain ⟨w,hw⟩ := he
  obtain ⟨b,hb⟩ := top_cochain P U l
  suffices hh : Exact (gap (shift p.2.val l) (shift q.2.val (topLinear P U l)) i U) from
    (step_gap _ _ _).mpr ⟨i,U,hi,hh⟩
  refine ⟨fun z => w z + b z.val.1,fun u v => ?_⟩
  have hc := hw u v
  unfold adjust at hc
  change (U (p.2.val u v)).toAdd - (q.2.val (i u) (i v)).toAdd + w (u*v) - w u - w v = 0 at hc
  simp only [adjust,gap,shift,map_mul U,hi]
  change (U (p.2.val u v)).toAdd + lin U (bil l u.val.1 v.val.1) -
    ((q.2.val (i u) (i v)).toAdd + bil (topLinear P U l) (P u.val.1) (P v.val.1)) +
    (w (u*v) + b (u.val.1+v.val.1)) - (w u + b u.val.1) - (w v + b v.val.1) = 0
  rw [eq_sub_of_add_eq' (hb u.val.1 v.val.1)]
  exact Eq.trans (by abel) hc

variable {A : Datum d e h} {r : Next A k}

abbrev Lower (r : Next A k) := ↥(LinearMap.ker (equations r))

theorem factor_shift_eq {g : Pair d → Vec h} (f f' : Factors (A,g) k)
    (l : Pair d → Vec k) (he : ∀ u v, additive f' u v =
      additive f u v + bil l u.val.1 v.val.1) :
    (⟨(A,g),f'⟩ : Fourth.Label d e h k) = addLabel ⟨(A,g),f⟩ l := by
  apply congrArg (Sigma.mk (A,g) (β := fun c => Factors c k))
  exact Subtype.ext (funext fun u => funext fun v => Multiplicative.toAdd.injective (he u v))

namespace Start

variable (o : Start r) {x y : Lower r} {p q : Pair d → Vec k}

theorem raw_shift (x : Lower r) (p l : Pair d → Vec k) :
    (o.raw (x,p+l)).val = addLabel (o.raw (x,p)).val l := by
  refine factor_shift_eq (A := A) (g := o.g+x.val.1) (o.raw (x,p)).val.2
    (o.raw (x,p+l)).val.2 l ?_
  rw [o.raw_eq (x,p+l),o.raw_eq (x,p)]
  intro u v
  have add (q : Pair d → Vec k) : o.cocycle (x,q) u v =
      o.cocycle (x,0) u v + bil q u.val.1 v.val.1 := o.top_add (x,0) q u v
  rw [add (p+l),add p]
  simp only [bil,Pi.add_apply,smul_add,Finset.sum_add_distrib,add_assoc]

theorem step_add {P : First d} {U : V k ≃* V k}
    (ht : OnTop (⟨A,r⟩ : Frame d e h k) P U)
    (hs : Step (o.raw (x,p)).val (o.raw (y,q)).val P) (l : Pair d → Vec k) :
    Step (o.raw (x,p+l)).val (o.raw (y,q+topLinear P U l)).val P := by
  rw [o.raw_shift,o.raw_shift]
  exact hs.addLabel (o.raw (x,p)).property (o.raw (y,q)).property ht l

end Start

#print axioms Start.step_add

end Gruppen2048.Binary.Fourth.Layer
