module

public import Gruppen2048.PcBlockCardShape
public import Gruppen2048.PcPairwiseMatch

/-!
Trennung von Codes durch reines Abzählen.

Trifft eine Codeliste jede Gruppe der Gestalt `p` und ist sie genau so lang
wie die Anzahl der Isomorphietypen dieser Gestalt, dann beschreiben ihre
Einträge paarweise nicht isomorphe Gruppen. Numerische Invarianten werden
dafür nicht benötigt.

Hinweis: `DistinctAt` muss über die obigen Importe sichtbar sein. Andernfalls
ist zusätzlich das Modul zu importieren, in dem `DistinctAt` definiert ist.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Der Isomorphietyp `u` wird durch eine Gruppentafel der Gestalt `p`
vertreten, die den Code `c` besitzt. -/
def ShapedTypeHasCode {m : ℕ} {p : List ℕ} (u : ShapedTypes m p) (c : Code) : Prop :=
  ∃ a : Law m, isoType a = u.val ∧ HasShape (Carrier a) p ∧ HasCode (Carrier a) c

/-- Eine Gruppentafel mit einer Gestalt hat einen endlichen Träger. -/
theorem finite_carrier_of_shape {m : ℕ} {p : List ℕ} {a : Law m}
    (h : HasShape (Carrier a) p) : Finite (Carrier a) :=
  Nat.finite_of_card_ne_zero (by
    rw [shape_card h]
    exact pow_ne_zero _ (by decide))

/-- Deckt die Liste `cs` alle Gruppen der Gestalt `p` ab, so besitzt jeder
Isomorphietyp dieser Gestalt einen Code aus `cs`. -/
theorem exists_code_of_shapedType {p : List ℕ} {cs : List Code} {m : ℕ}
    (hc : ∀ {G : Type} [Group G] [Finite G], HasShape G p → ∃ ss ∈ cs, HasCode G ss)
    (u : ShapedTypes m p) : ∃ c ∈ cs, ShapedTypeHasCode u c := by
  obtain ⟨_, a, rfl, hshape⟩ := u
  have : Finite (Carrier a) := finite_carrier_of_shape hshape
  obtain ⟨c, hmem, hcode⟩ := hc hshape
  exact ⟨c, hmem, a, rfl, hshape, hcode⟩

/-- Ein tatsächlich auftretender Code ist nicht von sich selbst verschieden. -/
theorem ShapedTypeHasCode.not_distinct_self {m : ℕ} {p : List ℕ}
    {u : ShapedTypes m p} {c : Code} (h : ShapedTypeHasCode u c) :
    ¬ DistinctAt p c c := by
  intro hd
  obtain ⟨a, _, hshape, hcode⟩ := h
  have : Finite (Carrier a) := finite_carrier_of_shape hshape
  exact hd hshape hcode hcode

/-- Codes verschiedener Isomorphietypen können nicht zur selben Gruppe
gehören. -/
theorem ShapedTypeHasCode.distinct {m : ℕ} {p : List ℕ}
    {u v : ShapedTypes m p} {c d : Code} (hne : u ≠ v)
    (hu : ShapedTypeHasCode u c) (hv : ShapedTypeHasCode v d) :
    DistinctAt p c d := by
  obtain ⟨a, ha, _, hac⟩ := hu
  obtain ⟨b, hb, _, hbd⟩ := hv
  intro G _ _ _ hr hs
  -- Eine gemeinsame Gruppe `G` liefert einen Isomorphismus der Vertreter.
  obtain ⟨e⟩ := hac.equiv hr
  obtain ⟨f⟩ := hs.equiv hbd
  have hab : isoType a = isoType b := (isoType_eq_iff a b).mpr ⟨e.trans f⟩
  exact hne (Subtype.ext (ha.symm.trans (hab.trans hb)))

/-- Deckt `cs` alle Gruppen der Gestalt `p` ab und stimmt die Länge von `cs`
mit der Anzahl der Isomorphietypen dieser Gestalt überein, so sind die
Einträge von `cs` paarweise verschieden. -/
theorem distinct_of_shape_count {p : List ℕ} {cs : List Code} {m : ℕ}
    (hc : ∀ {G : Type} [Group G] [Finite G], HasShape G p → ∃ ss ∈ cs, HasCode G ss)
    (hn : Nat.card (ShapedTypes m p) = cs.length) :
    cs.Pairwise (DistinctAt p) := by
  -- Die Überdeckung wird vor der Fallunterscheidung auf Typen übertragen.
  have ht : ∀ u : ShapedTypes m p, ∃ c ∈ cs, ShapedTypeHasCode u c :=
    fun u => exists_code_of_shapedType hc u
  clear hc
  cases cs with
  | nil => exact List.Pairwise.nil
  | cons c cs =>
    -- Eine positive Kardinalzahl erzwingt die Endlichkeit.
    have hfin : Finite (ShapedTypes m p) := Nat.finite_of_card_ne_zero (by
      rw [hn, List.length_cons]
      exact Nat.succ_ne_zero _)
    letI : Fintype (ShapedTypes m p) := Fintype.ofFinite _
    -- Liste aller Isomorphietypen ohne Wiederholungen.
    have hl : (Finset.univ : Finset (ShapedTypes m p)).toList.length
        = (c :: cs).length := by
      rw [Finset.length_toList, Finset.card_univ, ← Nat.card_eq_fintype_card, hn]
    have hx : (Finset.univ : Finset (ShapedTypes m p)).toList.Pairwise
        (fun u v => u ≠ v) :=
      Finset.nodup_toList _
    exact pairwise_of_matching (α := ShapedTypes m p)
      (R := fun u v => u ≠ v) (S := DistinctAt p)
      (M := @ShapedTypeHasCode m p) hl hx
      (fun u _ => ht u)
      (fun _ _ h => h.not_distinct_self)
      (fun _ _ _ _ hne hu hv =>
        ⟨ShapedTypeHasCode.distinct hne hu hv,
          ShapedTypeHasCode.distinct (Ne.symm hne) hv hu⟩)

end Gruppen2048.PC
