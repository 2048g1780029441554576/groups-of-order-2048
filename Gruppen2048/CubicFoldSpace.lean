module

public import Gruppen2048.CubicSpanAll
public import Gruppen2048.CubicPlaneLin

/-!
# Die Familie der festen Tensorabbildungen mit beschränktem Träger

Zu einem Automorphismus `P` der ersten Schicht und einem Unterraum `L` des
Zielraums bilden die unter `P` festen, zulässigen Tensorabbildungen mit
Erzeugnis in `L` einen Unterraum `family P L`. Diese Zuordnung ist monoton in
`L` und verträglich mit Durchschnitten sowie mit dem Nullraum. Damit lassen
sich die Abbildungen mit vorgegebenem Erzeugnis über den Verband der
Unterräume abzählen.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

variable {d : ℕ}

/-! ### Abgeschlossenheit der einzelnen Bedingungen -/

/-- Zu verschwindenden Koeffizienten gehört die Nullabbildung. -/
theorem family_diag_zero (x : Vec d) : diag (0 : Coeffs d) x = 0 := by
  simp only [diag, bil, Pi.zero_apply, smul_zero, Finset.sum_const_zero]

/-- Die Nullabbildung erfüllt das Tensorgesetz. -/
theorem family_law_zero : tensorLaw (0 : TensorFn d) := by
  intro x y
  have he : tensorPol (0 : TensorFn d) x y = 0 := by
    simp only [tensorPol, Pi.zero_apply, sub_zero]
  rw [he]
  simp only [Pi.zero_apply, Prod.snd_zero, Prod.fst_zero, LinearMap.zero_apply,
    add_zero]

/-- Die Nullabbildung ist ohne Einschränkung lösbar. -/
theorem family_in_zero : tensorIn (0 : TensorFn d) ⊤ := by
  intro U
  exact ⟨(0 : Coeffs d), Submodule.mem_top,
    fun x => (family_diag_zero x).trans (map_zero U).symm⟩

/-- Eine Summe lässt sich durch zwei Differenzen ausdrücken. -/
theorem family_add_eq (t u : TensorFn d) : t + u = t - (0 - u) := by
  rw [zero_sub, sub_neg_eq_add]

/-- Das Tensorgesetz ist unter Summen abgeschlossen. -/
theorem family_law_add {t u : TensorFn d} (ht : tensorLaw t) (hu : tensorLaw u) :
    tensorLaw (t + u) := by
  rw [family_add_eq t u]
  exact tensorLaw_sub ht (tensorLaw_sub family_law_zero hu)

/-- Die Lösbarkeit ist unter Summen abgeschlossen. -/
theorem family_in_add {t u : TensorFn d} (ht : tensorIn t ⊤) (hu : tensorIn u ⊤) :
    tensorIn (t + u) ⊤ := by
  rw [family_add_eq t u]
  exact tensorIn_sub ht (tensorIn_sub family_in_zero hu)

/-- Der Transport entlang `P` erhält die Nullabbildung. -/
theorem family_move_zero (P : First d) :
    tensorMove P (0 : TensorFn d) = 0 := by
  funext x
  change pullPair P (0 : Target d) = 0
  first
    | exact map_zero (pullPair P)
    | exact Prod.ext (LinearMap.ext fun _ => rfl) rfl
    | simp [pullPair]

/-- Der Transport entlang `P` ist additiv. -/
theorem family_move_add (P : First d) (t u : TensorFn d) :
    tensorMove P (t + u) = tensorMove P t + tensorMove P u := by
  funext x
  change pullPair P (t (P.symm x) + u (P.symm x)) =
    pullPair P (t (P.symm x)) + pullPair P (u (P.symm x))
  first
    | exact map_add (pullPair P) _ _
    | exact Prod.ext (LinearMap.ext fun _ => rfl) rfl
    | simp [pullPair]

/-- Das Erzeugnis liegt genau dann in `L`, wenn alle Werte in `L` liegen. -/
theorem family_span_le_iff (t : TensorFn d) (L : Submodule F (Target d)) :
    tensorSpan t ≤ L ↔ ∀ x, t x ∈ L := by
  constructor
  · intro h x
    have hx : t x ∈ tensorSpan t :=
      Submodule.subset_span (Set.mem_range_self x)
    exact h hx
  · intro h
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    exact SetLike.mem_coe.mpr (h x)

/-- Das Erzeugnis der Nullabbildung liegt in jedem Unterraum. -/
theorem family_span_zero (L : Submodule F (Target d)) :
    tensorSpan (0 : TensorFn d) ≤ L :=
  (family_span_le_iff _ L).mpr fun _ => L.zero_mem

/-- Die Schranke an das Erzeugnis ist unter Summen abgeschlossen. -/
theorem family_span_add {t u : TensorFn d} {L : Submodule F (Target d)}
    (ht : tensorSpan t ≤ L) (hu : tensorSpan u ≤ L) :
    tensorSpan (t + u) ≤ L :=
  (family_span_le_iff _ L).mpr fun x =>
    L.add_mem ((family_span_le_iff t L).mp ht x) ((family_span_le_iff u L).mp hu x)

/-- Die Nullabbildung erfüllt alle Bedingungen der Familie. -/
theorem family_zero_spec (P : First d) (L : Submodule F (Target d)) :
    tensorLaw (0 : TensorFn d) ∧ tensorIn (0 : TensorFn d) ⊤ ∧
      tensorMove P (0 : TensorFn d) = 0 ∧ tensorSpan (0 : TensorFn d) ≤ L :=
  ⟨family_law_zero, family_in_zero, family_move_zero P, family_span_zero L⟩

/-! ### Die Familie als Unterraum -/

/-- Alle zulässigen, unter `P` festen Tensorabbildungen mit Erzeugnis in `L`. -/
def family (P : First d) (L : Submodule F (Target d)) :
    Submodule F (TensorFn d) where
  carrier := {t | tensorLaw t ∧ tensorIn t ⊤ ∧ tensorMove P t = t ∧ tensorSpan t ≤ L}
  zero_mem' := family_zero_spec P L
  add_mem' := by
    rintro t u ⟨ht, hti, htm, hts⟩ ⟨hu, hui, hum, hus⟩
    have hm : tensorMove P (t + u) = t + u := by
      rw [family_move_add P t u, htm, hum]
    exact ⟨family_law_add ht hu, family_in_add hti hui, hm, family_span_add hts hus⟩
  smul_mem' := by
    intro c t ht
    -- Über dem Körper mit zwei Elementen gibt es nur zwei Skalare.
    rcases scalar_cases c with hc | hc
    · rw [hc, zero_smul]
      exact family_zero_spec P L
    · rw [hc, one_smul]
      exact ht

/-- Die definierende Eigenschaft der Familie. -/
theorem mem_family (P : First d) (L : Submodule F (Target d)) (t : TensorFn d) :
    t ∈ family P L ↔
      tensorLaw t ∧ tensorIn t ⊤ ∧ tensorMove P t = t ∧ tensorSpan t ≤ L :=
  Iff.rfl

/-- Die Zugehörigkeit zerfällt in die Zugehörigkeit zur vollen Familie und
die Schranke an das Erzeugnis. -/
theorem mem_family_iff_top (P : First d) (L : Submodule F (Target d))
    (t : TensorFn d) :
    t ∈ family P L ↔ t ∈ family P ⊤ ∧ tensorSpan t ≤ L := by
  constructor
  · intro ht
    obtain ⟨h1, h2, h3, h4⟩ := (mem_family P L t).mp ht
    exact ⟨(mem_family P ⊤ t).mpr ⟨h1, h2, h3, le_top⟩, h4⟩
  · rintro ⟨ht, h4⟩
    obtain ⟨h1, h2, h3, _⟩ := (mem_family P ⊤ t).mp ht
    exact (mem_family P L t).mpr ⟨h1, h2, h3, h4⟩

/-- Jedes Mitglied der vollen Familie liegt in der Familie seines eigenen
Erzeugnisses. -/
theorem mem_family_span (P : First d) {t : TensorFn d} (ht : t ∈ family P ⊤) :
    t ∈ family P (tensorSpan t) :=
  (mem_family_iff_top P (tensorSpan t) t).mpr ⟨ht, le_rfl⟩

/-! ### Verträglichkeit mit dem Verband der Unterräume -/

/-- Die Familie ist monoton in der Schranke an das Erzeugnis. -/
theorem family_mono (P : First d) {L L' : Submodule F (Target d)} (h : L ≤ L') :
    family P L ≤ family P L' := by
  intro t ht
  obtain ⟨h1, h2, h3, h4⟩ := (mem_family P L t).mp ht
  exact (mem_family P L' t).mpr ⟨h1, h2, h3, h4.trans h⟩

/-- Die Familie ist mit binären Durchschnitten verträglich. -/
theorem family_inf (P : First d) (L L' : Submodule F (Target d)) :
    family P (L ⊓ L') = family P L ⊓ family P L' := by
  refine Submodule.ext fun t => ?_
  constructor
  · intro ht
    exact Submodule.mem_inf.mpr
      ⟨family_mono P inf_le_left ht, family_mono P inf_le_right ht⟩
  · intro ht
    obtain ⟨hl, hr⟩ := Submodule.mem_inf.mp ht
    obtain ⟨h1, h2, h3, h4⟩ := (mem_family P L t).mp hl
    obtain ⟨_, _, _, h5⟩ := (mem_family P L' t).mp hr
    exact (mem_family P (L ⊓ L') t).mpr ⟨h1, h2, h3, le_inf h4 h5⟩

/-- Zum Nullraum gehört nur die Nullabbildung. -/
theorem family_bot (P : First d) :
    family P (⊥ : Submodule F (Target d)) = ⊥ := by
  refine Submodule.ext fun t => ?_
  constructor
  · intro ht
    obtain ⟨_, _, _, h4⟩ := (mem_family P ⊥ t).mp ht
    refine (Submodule.mem_bot F).mpr (funext fun x => ?_)
    exact (Submodule.mem_bot F).mp ((family_span_le_iff t ⊥).mp h4 x)
  · intro ht
    have h0 : t = 0 := (Submodule.mem_bot F).mp ht
    rw [h0]
    exact (family P ⊥).zero_mem

/-- Die Familie ist mit beliebigen nichtleeren Durchschnitten verträglich. -/
theorem family_iInf {ι : Type*} [Nonempty ι] (P : First d)
    (L : ι → Submodule F (Target d)) :
    family P (⨅ i, L i) = ⨅ i, family P (L i) := by
  refine Submodule.ext fun t => ?_
  constructor
  · intro ht
    exact (Submodule.mem_iInf _).mpr fun i => family_mono P (iInf_le L i) ht
  · intro ht
    have hall : ∀ i, t ∈ family P (L i) := (Submodule.mem_iInf _).mp ht
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    obtain ⟨h1, h2, h3, _⟩ := (mem_family P (L i) t).mp (hall i)
    refine (mem_family P (⨅ i, L i) t).mpr ⟨h1, h2, h3, le_iInf fun j => ?_⟩
    exact ((mem_family P (L j) t).mp (hall j)).2.2.2

/-- Schranken mit trivialem Durchschnitt liefern Familien mit trivialem
Durchschnitt. -/
theorem family_inf_eq_bot (P : First d) {L L' : Submodule F (Target d)}
    (h : L ⊓ L' = ⊥) : family P L ⊓ family P L' = ⊥ := by
  rw [← family_inf P L L', h, family_bot P]

/-- Ein von null verschiedenes Mitglied hat ein von null verschiedenes
Erzeugnis. -/
theorem family_span_ne_bot (P : First d) {L : Submodule F (Target d)}
    {t : TensorFn d} (ht : t ∈ family P L) (h0 : t ≠ 0) :
    tensorSpan t ≠ ⊥ := by
  intro hs
  obtain ⟨h1, h2, h3, _⟩ := (mem_family P L t).mp ht
  have hb : t ∈ family P (⊥ : Submodule F (Target d)) :=
    (mem_family P ⊥ t).mpr ⟨h1, h2, h3, le_of_eq hs⟩
  rw [family_bot P] at hb
  exact h0 ((Submodule.mem_bot F).mp hb)

end Gruppen2048.Binary.Third.Pairing.Fold
