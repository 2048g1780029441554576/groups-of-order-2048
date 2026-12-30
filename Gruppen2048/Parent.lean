module

public import Gruppen2048.Series
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Elternquotienten der unteren Exponent-2-Reihe

Ist Pᵢ das letzte nichttriviale Glied, so ist G/Pᵢ der Elternquotient.
Beim Teilen durch eine echte Untergruppe von Pᵢ bleibt die Klasse
erhalten. Der Elternquotient ändert sich dabei nur bis auf Isomorphie.
Der Satz `parent_reduction_2048` setzt dies für die Zählung mit mindestens
zweidimensionaler letzter Schicht und Gruppenordnung 2048 ein.
-/

@[expose] public section

namespace Gruppen2048

variable {G H : Type*} [Group G] [Group H] {i : ℕ}

/-- Die Exponent-2-Klasse ist der erste Index mit trivialem Reihenglied.
Insbesondere hat die triviale Gruppe Klasse 0. -/
def HasSeriesClass (G : Type*) [Group G] (c : ℕ) : Prop :=
  ∀ j, series G j = ⊥ ↔ c ≤ j

theorem hasSeriesClass_succ_iff :
    HasSeriesClass G (i + 1) ↔ series G (i + 1) = ⊥ ∧ series G i ≠ ⊥ := by
  constructor
  · intro h
    exact ⟨(h _).mpr le_rfl, fun he ↦ Nat.not_succ_le_self i ((h i).mp he)⟩
  · rintro ⟨hend, hprev⟩ j
    exact ⟨fun hj ↦ Nat.lt_of_not_ge (fun h ↦ hprev (series_stays h hj)),
      fun h ↦ series_stays h hend⟩

theorem hasSeriesClass_iso (e : G ≃* H) :
    HasSeriesClass G i ↔ HasSeriesClass H i := by
  unfold HasSeriesClass
  apply forall_congr'
  intro j
  rw [← series_iso e j, Subgroup.map_eq_bot_iff_of_injective _ e.injective]

/-- Das letzte Glied ist charakteristisch und zentral. Als eigene Gruppe
ist es abelsch, und jedes seiner Elemente hat Quadrat 1. -/
theorem series_last_elementary (hend : series G (i + 1) = ⊥) :
    (series G i).Characteristic ∧ series G i ≤ Subgroup.center G ∧
    IsMulCommutative (series G i) ∧ ∀ x : series G i, x ^ 2 = 1 := by
  obtain ⟨hsq, hc⟩ := (series_succ_eq_bot_iff i).mp hend
  refine ⟨inferInstance, hc, ?_, ?_⟩
  · exact Subgroup.le_centralizer_iff_isMulCommutative.mp
      (hc.trans (Subgroup.center_le_centralizer _))
  · intro x
    exact Subtype.ext (hsq x x.property)

/-- Ein Reihenglied verschwindet im Quotienten genau dann, wenn es
im Kern der Projektion enthalten ist. -/
theorem series_quotient_eq_bot_iff (N : Subgroup G) [N.Normal] (j : ℕ) :
    series (G ⧸ N) j = ⊥ ↔ series G j ≤ N := by
  rw [← series_map (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N),
    Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']

/-- Die Klasse sinkt um genau eins, wenn man das ganze letzte Glied
herausdividiert. Dies gilt auch für i = 0. -/
theorem parent_has_class (hend : series G (i + 1) = ⊥) (hi : series G i ≠ ⊥) :
    HasSeriesClass (G ⧸ series G i) i := by
  intro j
  rw [series_quotient_eq_bot_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ series_antitone h⟩
  by_contra! hji
  have he : series G j = series G i := le_antisymm h (series_antitone hji.le)
  have hj : series G (j + 1) = ⊥ := by rw [series_succ, he, ← series_succ, hend]
  exact hi (series_stays hji hj)

/-- Die Zuordnung des Elternquotienten respektiert Isomorphismen.
Damit ist sein Isomorphietyp unabhängig von der Wahl des Vertreters. -/
def seriesQuotientCongr (e : G ≃* H) (i : ℕ) : (G ⧸ series G i) ≃* (H ⧸ series H i) :=
  QuotientGroup.congr _ _ e (series_iso e i)

/-- Dritter Isomorphiesatz für ein beliebiges Glied Pᵢ der Reihe. -/
def seriesQuotientEquiv {N : Subgroup G} [N.Normal] (hN : N ≤ series G i) :
    ((G ⧸ N) ⧸ series (G ⧸ N) i) ≃* (G ⧸ series G i) :=
  (QuotientGroup.quotientMulEquivOfEq
    (series_map (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) i).symm).trans
      (QuotientGroup.quotientQuotientEquivQuotient N (series G i) hN)

@[simp] theorem seriesQuotientEquiv_mk {N : Subgroup G} [N.Normal] (hN : N ≤ series G i)
    (x : G) : seriesQuotientEquiv hN (x : G ⧸ N) = (x : G ⧸ series G i) := by
  rw [seriesQuotientEquiv, MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk,
    QuotientGroup.quotientQuotientEquivQuotient_apply_mk]

/-- Befindet sich der Kern N in Pᵢ, dann hat das i-te Glied im Quotienten
die Ordnung |Pᵢ| / |N|. Die Produktform vermeidet jede Rundung. -/
theorem series_quotient_card_mul [Finite G] {N : Subgroup G} [N.Normal]
    (hN : N ≤ series G i) :
    Nat.card (series (G ⧸ N) i) * Nat.card N = Nat.card (series G i) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := G ⧸ series G i))
  calc
    Nat.card (G ⧸ series G i) * (Nat.card (series (G ⧸ N) i) * Nat.card N)
        = Nat.card (G ⧸ N) * Nat.card N := by
      rw [← Nat.mul_assoc, ← Nat.card_congr (seriesQuotientEquiv hN).toEquiv,
        ← (series (G ⧸ N) i).card_eq_card_quotient_mul_card_subgroup]
    _ = Nat.card (G ⧸ series G i) * Nat.card (series G i) := by
      rw [← N.card_eq_card_quotient_mul_card_subgroup,
        ← (series G i).card_eq_card_quotient_mul_card_subgroup]

/-- Alle früheren Schichtgrößen bleiben erhalten. Für i ≥ 2 gilt dies
insbesondere für die ersten beiden Schichten, die d und e bestimmen. -/
theorem series_layer_order_quotient [Finite G] {N : Subgroup G} [N.Normal]
    (hN : N ≤ series G i) {j : ℕ} (hj : j < i) :
    Nat.card (series (G ⧸ N) j) / Nat.card (series (G ⧸ N) (j + 1)) =
      Nat.card (series G j) / Nat.card (series G (j + 1)) := by
  rw [← series_quotient_card_mul (hN.trans (series_antitone hj.le)),
    ← series_quotient_card_mul (hN.trans (series_antitone hj)),
    Nat.mul_div_mul_right _ _ Nat.card_pos]

/-- Das Herausdividieren einer Geraden senkt die Dimension der
letzten Schicht genau um eins. -/
theorem series_quotient_line_card [Finite G] {N : Subgroup G} [N.Normal]
    (hN : N ≤ series G i) (hline : Nat.card N = 2) {k : ℕ}
    (hk : Nat.card (series G i) = 2 ^ (k + 1)) :
    Nat.card (series (G ⧸ N) i) = 2 ^ k := by
  have h := series_quotient_card_mul hN
  rw [hline, hk, pow_succ] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos 1) h

/-- Jede Untergruppe der letzten Schicht ist normal in G. -/
theorem last_subgroup_normal (hend : series G (i + 1) = ⊥)
    {N : Subgroup G} (hN : N ≤ series G i) : N.Normal :=
  Subgroup.normal_of_le_center (hN.trans (series_last_elementary hend).2.1)

/-- Eine echte Untergruppe der letzten Schicht als Kern lässt sowohl
die Klasse als auch den Isomorphietyp des Elternquotienten unverändert. -/
theorem proper_last_quotient (hend : series G (i + 1) = ⊥)
    {N : Subgroup G} [N.Normal] (hN : N < series G i) :
    HasSeriesClass (G ⧸ N) (i + 1) ∧
    Nonempty (((G ⧸ N) ⧸ series (G ⧸ N) i) ≃* (G ⧸ series G i)) := by
  refine ⟨hasSeriesClass_succ_iff.mpr ⟨?_, ?_⟩, ⟨seriesQuotientEquiv hN.le⟩⟩
  · rw [series_quotient_eq_bot_iff, hend]
    exact bot_le
  · exact fun h ↦ hN.not_ge ((series_quotient_eq_bot_iff N i).mp h)

/-- Bei mindestens vier Elementen liefert jedes nichttriviale Element
der letzten Schicht eine echte Untergruppe der Ordnung zwei. -/
theorem exists_last_line (hend : series G (i + 1) = ⊥)
    (hsize : 4 ≤ Nat.card (series G i)) :
    ∃ N : Subgroup G, N < series G i ∧ Nat.card N = 2 ∧ N.Normal := by
  obtain hbot | ⟨x, hx, hx1⟩ := (series G i).bot_or_exists_ne_one
  · rw [hbot, Subgroup.card_bot] at hsize
    omega
  have hle : Subgroup.zpowers x ≤ series G i := Subgroup.zpowers_le.mpr hx
  have hcard : Nat.card (Subgroup.zpowers x) = 2 := by
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (((series_succ_eq_bot_iff i).mp hend).1 x hx) hx1
  refine ⟨_, lt_of_le_of_ne hle ?_, hcard, last_subgroup_normal hend hle⟩
  intro he
  rw [← he, hcard] at hsize
  omega

/-- Der Reduktionsschritt für Gruppen der Ordnung 2048, insbesondere
für die Klassen 4 und 5. Der Elternquotient hat höchstens 512 Elemente.
Es gibt einen Quotienten der Ordnung 1024 mit derselben Klasse und
demselben Elternquotienten bis auf Isomorphie. -/
theorem parent_reduction_2048 (hG : Nat.card G = 2048) (hend : series G (i + 1) = ⊥)
    (hsize : 4 ≤ Nat.card (series G i)) :
    HasSeriesClass G (i + 1) ∧ HasSeriesClass (G ⧸ series G i) i ∧
    Nat.card (G ⧸ series G i) ≤ 512 ∧
    ∃ (N : Subgroup G) (_ : N.Normal), N < series G i ∧ Nat.card N = 2 ∧
      Nat.card (G ⧸ N) = 1024 ∧ HasSeriesClass (G ⧸ N) (i + 1) ∧
      Nonempty (((G ⧸ N) ⧸ series (G ⧸ N) i) ≃* (G ⧸ series G i)) := by
  obtain ⟨N, hN, hcard, hnormal⟩ := exists_last_line hend hsize
  have hi : series G i ≠ ⊥ := ne_bot_of_gt hN
  refine ⟨hasSeriesClass_succ_iff.mpr ⟨hend, hi⟩, parent_has_class hend hi, ?_,
    N, hnormal, hN, hcard, ?_, proper_last_quotient hend hN⟩
  · have h := Nat.mul_le_mul_left (Nat.card (G ⧸ series G i)) hsize
    rw [← (series G i).card_eq_card_quotient_mul_card_subgroup, hG] at h
    omega
  · rw [N.card_eq_card_quotient_mul_card_subgroup, hcard] at hG
    omega

end Gruppen2048
