module

public import Gruppen2048.CubicPlaneMass

/-! Die Anzahl der reinen Daten zu einem festen Paar von Linearformen.
Ist das Paar zulässig, so zählt sie die von null verschiedenen festen
Linearformen, andernfalls ist sie null. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Plane

open Intrinsic

variable {d : ℕ}

/-- Ein Paar verschiedener, von null verschiedener Linearformen ist zulässig,
wenn der Basiswechsel die aufgespannte Ebene in sich abbildet. -/
def PureAdmissible (P : First d) (l g : Covec d) : Prop :=
  l ≠ 0 ∧ g ≠ 0 ∧ l ≠ g ∧
    pullForm P l ∈ Submodule.span F ({l,g} : Set (Covec d)) ∧
    pullForm P g ∈ Submodule.span F ({l,g} : Set (Covec d))

/-- Die Anzahl der von null verschiedenen Linearformen, die fest bleiben. -/
noncomputable def fixedForms (P : First d) :=
  Nat.card {b : Covec d // b ≠ 0 ∧ pullForm P b = b}

/-- Die erste Komponente des Index ist die erste Trägerform. -/
theorem pureIndex_l {P : First d} {a : Pure P} {l g : Covec d}
    (h : pureIndex a = (l,g)) : a.l = l := by
  have hh := congrArg Prod.fst h
  exact hh

/-- Die zweite Komponente des Index ist die zweite Trägerform. -/
theorem pureIndex_g {P : First d} {a : Pure P} {l g : Covec d}
    (h : pureIndex a = (l,g)) : a.g = g := by
  have hh := congrArg Prod.snd h
  exact hh

/-- Die Trägerformen reiner Daten bilden stets ein zulässiges Paar. -/
theorem pure_admissible (P : First d) (a : Pure P) :
    PureAdmissible P a.l a.g := by
  have h := (pureTensor_fixed P a.l a.g a.b a.hl a.hg a.ne a.hb).mp a.fixed
  exact ⟨a.hl, a.hg, a.ne, h.1, h.2.1⟩

/-- Die dritte Form reiner Daten bleibt unter dem Basiswechsel fest. -/
theorem pure_form_fixed (P : First d) (a : Pure P) : pullForm P a.b = a.b :=
  ((pureTensor_fixed P a.l a.g a.b a.hl a.hg a.ne a.hb).mp a.fixed).2.2

/-- Zu einem zulässigen Paar entsprechen die reinen Daten genau den von null
verschiedenen festen Linearformen. -/
noncomputable def pureFiberEquiv (P : First d) (l g : Covec d)
    (h : PureAdmissible P l g) :
    {a : Pure P // pureIndex a = (l,g)} ≃
      {b : Covec d // b ≠ 0 ∧ pullForm P b = b} where
  toFun a := ⟨a.val.b, a.val.hb, pure_form_fixed P a.val⟩
  invFun b :=
    ⟨{ l := l
       g := g
       b := b.val
       hl := h.1
       hg := h.2.1
       ne := h.2.2.1
       hb := b.property.1
       fixed :=
        (pureTensor_fixed P l g b.val h.1 h.2.1 h.2.2.1 b.property.1).mpr
          ⟨h.2.2.2.1, h.2.2.2.2, b.property.2⟩ }, rfl⟩
  left_inv a := by
    apply Subtype.ext
    exact Pure.ext (pureIndex_l a.property).symm (pureIndex_g a.property).symm rfl
  right_inv b := by
    apply Subtype.ext
    rfl

/-- Bei einem zulässigen Paar zählt man die festen Linearformen. -/
theorem pure_count_admissible (P : First d) (l g : Covec d)
    (h : PureAdmissible P l g) : pureCount P l g = fixedForms P := by
  unfold pureCount fixedForms
  exact Nat.card_congr (pureFiberEquiv P l g h)

/-- Zu einem unzulässigen Paar gibt es keine reinen Daten. -/
theorem pure_count_not_admissible (P : First d) (l g : Covec d)
    (h : ¬ PureAdmissible P l g) : pureCount P l g = 0 := by
  have he : IsEmpty {a : Pure P // pureIndex a = (l,g)} := by
    refine ⟨fun a => h ?_⟩
    have ha := pure_admissible P a.val
    rw [pureIndex_l a.property, pureIndex_g a.property] at ha
    exact ha
  unfold pureCount
  exact Nat.card_of_isEmpty

open scoped Classical in
/-- Die Anzahl der reinen Daten hängt nur über die Zulässigkeit vom Paar ab. -/
theorem pure_count (P : First d) (l g : Covec d) :
    pureCount P l g = if PureAdmissible P l g then fixedForms P else 0 := by
  by_cases h : PureAdmissible P l g
  · rw [if_pos h]
    exact pure_count_admissible P l g h
  · rw [if_neg h]
    exact pure_count_not_admissible P l g h

open scoped Classical in
/-- Die Anzahl der festen Linearformen als Summe über alle Linearformen. -/
theorem fixedForms_sum (P : First d) [Fintype (Covec d)] :
    fixedForms P =
      ∑ b : Covec d, if b ≠ 0 ∧ pullForm P b = b then (1:ℕ) else 0 := by
  unfold fixedForms
  refine Eq.trans Nat.card_eq_fintype_card ?_
  refine Eq.trans (Fintype.card_subtype _) ?_
  refine Eq.trans (Finset.card_filter _ _) ?_
  refine Finset.sum_congr rfl (fun b _ => ?_)
  -- Der Vergleich ist unabhängig von den gewählten Entscheidungsverfahren.
  by_cases h : b ≠ 0 ∧ pullForm P b = b
  · exact (if_pos h).trans (if_pos h).symm
  · exact (if_neg h).trans (if_neg h).symm

end Gruppen2048.Binary.Third.Plane
