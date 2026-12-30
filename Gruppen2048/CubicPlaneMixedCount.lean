module

public import Gruppen2048.CubicPlaneMass

/-! Die Anzahl der gemischten Daten zu einem festen Paar von Trägerformen.
Hält der Basiswechsel beide Formen fest, so ist sie das Produkt zweier
Linienzahlen. Vertauscht er sie, so zählt sie die Linien, die unter dem
Quadrat fest sind. In allen anderen Fällen ist sie null. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Plane

variable {d : ℕ} {P : First d}

/-- Die unter `P` festen Linien mit vorgegebener Trägerform. -/
abbrev FixedLine (P : First d) (l : Covec d) :=
  {u : Line d // u.l = l ∧ actLine P u = u}

/-- Die Anzahl der festen Linien mit vorgegebener Trägerform. -/
noncomputable def lineNumber (P : First d) (l : Covec d) :=
  Nat.card (FixedLine P l)

/-- Aus dem Bild einer Linie folgt das Bild ihrer Trägerform. -/
theorem actLine_form {u v : Line d} (h : actLine P u = v) :
    pullForm P u.l = v.l := by
  rw [← actLine_l P u, h]

/-- Ohne feste Trägerform gibt es keine festen Linien. -/
theorem lineNumber_eq_zero (P : First d) {l : Covec d}
    (h : pullForm P l ≠ l) : lineNumber P l = 0 := by
  have he : IsEmpty (FixedLine P l) := by
    refine ⟨fun u => ?_⟩
    have hh := actLine_form u.property.2
    rw [u.property.1] at hh
    exact h hh
  unfold lineNumber
  exact Nat.card_of_isEmpty

/-- Die erste Trägerform wird vom Index abgelesen. -/
theorem mixedIndex_u {l g : Covec d} {a : Mixed P}
    (h : mixedIndex a = (l,g)) : a.u.l = l :=
  congrArg Prod.fst h

/-- Die zweite Trägerform wird vom Index abgelesen. -/
theorem mixedIndex_v {l g : Covec d} {a : Mixed P}
    (h : mixedIndex a = (l,g)) : a.v.l = g :=
  congrArg Prod.snd h

/-- Bei fester erster Trägerform sind beide Linien fest. -/
theorem Mixed.keep (a : Mixed P) (h : pullForm P a.u.l = a.u.l) :
    actLine P a.u = a.u ∧ actLine P a.v = a.v := by
  rcases (mixed_fixed_actLine P a.u a.v a.ne).mp a.fixed with hh | hh
  · exact hh
  · exact absurd (h.symm.trans (actLine_form hh.1)) a.ne

/-- Bei bewegter erster Trägerform werden die Linien vertauscht. -/
theorem Mixed.exchange (a : Mixed P) (h : pullForm P a.u.l ≠ a.u.l) :
    actLine P a.u = a.v ∧ actLine P a.v = a.u := by
  rcases (mixed_fixed_actLine P a.u a.v a.ne).mp a.fixed with hh | hh
  · exact absurd (actLine_form hh.1) h
  · exact hh

/-- Der erhaltene Fall, ausgedrückt durch den Index. -/
theorem mixedIndex_keep {l g : Covec d} {a : Mixed P}
    (h : mixedIndex a = (l,g)) (hl : pullForm P l = l) :
    actLine P a.u = a.u ∧ actLine P a.v = a.v := by
  apply a.keep
  rw [mixedIndex_u h]
  exact hl

/-- Der vertauschte Fall, ausgedrückt durch den Index. -/
theorem mixedIndex_swap {l g : Covec d} {a : Mixed P}
    (h : mixedIndex a = (l,g)) (hne : l ≠ g) (hl : pullForm P l = g) :
    actLine P a.u = a.v ∧ actLine P a.v = a.u := by
  apply a.exchange
  rw [mixedIndex_u h, hl]
  exact hne.symm

/-- Gibt es ein gemischtes Datum, so werden die beiden Trägerformen
festgehalten oder vertauscht. -/
theorem mixedIndex_cases {l g : Covec d} {a : Mixed P}
    (h : mixedIndex a = (l,g)) :
    (pullForm P l = l ∧ pullForm P g = g) ∨
      (pullForm P l = g ∧ pullForm P g = l) := by
  have hu := mixedIndex_u h
  have hv := mixedIndex_v h
  rcases (mixed_fixed_actLine P a.u a.v a.ne).mp a.fixed with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · have f1 := actLine_form h1
    have f2 := actLine_form h2
    rw [hu] at f1
    rw [hv] at f2
    exact Or.inl ⟨f1,f2⟩
  · have f1 := actLine_form h1
    have f2 := actLine_form h2
    rw [hu, hv] at f1
    rw [hu, hv] at f2
    exact Or.inr ⟨f1,f2⟩

/-- Zwei feste Linien mit verschiedenen Trägerformen bilden ein
gemischtes Datum. -/
noncomputable def mixedOfFixed {l g : Covec d} (hne : l ≠ g)
    (u : FixedLine P l) (v : FixedLine P g) : Mixed P :=
  have hn : u.val.l ≠ v.val.l :=
    fun h => hne (u.property.1.symm.trans (h.trans v.property.1))
  ⟨u.val, v.val, hn,
    (mixed_fixed_actLine P u.val v.val hn).mpr
      (Or.inl ⟨u.property.2,v.property.2⟩)⟩

/-- Die Trägerform des Bildes einer Linie über `l`. -/
theorem swap_form {l g : Covec d} (hl : pullForm P l = g)
    (u : FixedLine (P * P) l) : (actLine P u.val).l = g := by
  rw [actLine_l P u.val, u.property.1, hl]

/-- Eine unter dem Quadrat feste Linie bildet mit ihrem Bild ein
gemischtes Datum. -/
noncomputable def mixedOfSquare {l g : Covec d} (hne : l ≠ g)
    (hl : pullForm P l = g) (u : FixedLine (P * P) l) : Mixed P :=
  have hn : u.val.l ≠ (actLine P u.val).l :=
    fun h => hne (u.property.1.symm.trans (h.trans (swap_form hl u)))
  ⟨u.val, actLine P u.val, hn,
    (mixed_fixed_actLine P u.val (actLine P u.val) hn).mpr
      (Or.inr ⟨rfl,(actLine_mul P P u.val).symm.trans u.property.2⟩)⟩

/-- Im erhaltenen Fall sind die gemischten Daten die Paare fester Linien. -/
noncomputable def mixedKeepEquiv (P : First d) {l g : Covec d} (hne : l ≠ g)
    (hl : pullForm P l = l) :
    {a : Mixed P // mixedIndex a = (l,g)} ≃ FixedLine P l × FixedLine P g where
  toFun x :=
    (⟨x.val.u, mixedIndex_u x.property, (mixedIndex_keep x.property hl).1⟩,
      ⟨x.val.v, mixedIndex_v x.property, (mixedIndex_keep x.property hl).2⟩)
  invFun y :=
    ⟨mixedOfFixed hne y.1 y.2, Prod.ext y.1.property.1 y.2.property.1⟩
  left_inv _ := Subtype.ext (Mixed.ext rfl rfl)
  right_inv _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

/-- Im vertauschten Fall bestimmt die erste Linie das gemischte Datum. -/
noncomputable def mixedSwapEquiv (P : First d) {l g : Covec d} (hne : l ≠ g)
    (hl : pullForm P l = g) :
    {a : Mixed P // mixedIndex a = (l,g)} ≃ FixedLine (P * P) l where
  toFun x :=
    ⟨x.val.u, mixedIndex_u x.property,
      (actLine_mul P P x.val.u).trans
        ((congrArg (actLine P) (mixedIndex_swap x.property hne hl).1).trans
          (mixedIndex_swap x.property hne hl).2)⟩
  invFun u :=
    ⟨mixedOfSquare hne hl u, Prod.ext u.property.1 (swap_form hl u)⟩
  left_inv x :=
    Subtype.ext (Mixed.ext rfl (mixedIndex_swap x.property hne hl).1)
  right_inv _ := Subtype.ext rfl

/-- Gleiche Trägerformen kommen bei gemischten Daten nicht vor. -/
theorem mixedCount_diag (P : First d) {l g : Covec d} (h : l = g) :
    mixedCount P l g = 0 := by
  have he : IsEmpty {a : Mixed P // mixedIndex a = (l,g)} :=
    ⟨fun x => x.val.ne
      ((mixedIndex_u x.property).trans (h.trans (mixedIndex_v x.property).symm))⟩
  unfold mixedCount
  exact Nat.card_of_isEmpty

/-- Die Anzahl im erhaltenen Fall. -/
theorem mixedCount_keep (P : First d) {l g : Covec d} (hne : l ≠ g)
    (hl : pullForm P l = l) :
    mixedCount P l g = lineNumber P l * lineNumber P g :=
  (Nat.card_congr (mixedKeepEquiv P hne hl)).trans
    (Nat.card_prod (FixedLine P l) (FixedLine P g))

/-- Die Anzahl im vertauschten Fall. -/
theorem mixedCount_swap (P : First d) {l g : Covec d} (hne : l ≠ g)
    (hl : pullForm P l = g) :
    mixedCount P l g = lineNumber (P * P) l :=
  Nat.card_congr (mixedSwapEquiv P hne hl)

/-- Werden die Trägerformen weder festgehalten noch vertauscht, so gibt es
keine gemischten Daten. -/
theorem mixedCount_empty (P : First d) {l g : Covec d}
    (hk : ¬ (pullForm P l = l ∧ pullForm P g = g))
    (hs : ¬ (pullForm P l = g ∧ pullForm P g = l)) :
    mixedCount P l g = 0 := by
  have he : IsEmpty {a : Mixed P // mixedIndex a = (l,g)} :=
    ⟨fun x => (mixedIndex_cases x.property).elim hk hs⟩
  unfold mixedCount
  exact Nat.card_of_isEmpty

open scoped Classical in
/-- Die vollständige Formel für die Anzahl der gemischten Daten zu einem
Paar von Trägerformen. -/
theorem mixed_count (P : First d) (l g : Covec d) :
    mixedCount P l g =
      if l = g then 0
      else if pullForm P l = l ∧ pullForm P g = g then
        lineNumber P l * lineNumber P g
      else if pullForm P l = g ∧ pullForm P g = l then
        lineNumber (P * P) l
      else 0 := by
  by_cases h : l = g
  · rw [if_pos h]
    exact mixedCount_diag P h
  · rw [if_neg h]
    by_cases hk : pullForm P l = l ∧ pullForm P g = g
    · rw [if_pos hk]
      exact mixedCount_keep P h hk.1
    · rw [if_neg hk]
      by_cases hs : pullForm P l = g ∧ pullForm P g = l
      · rw [if_pos hs]
        exact mixedCount_swap P h hs.1
      · rw [if_neg hs]
        exact mixedCount_empty P hk hs

end Gruppen2048.Binary.Third.Plane
