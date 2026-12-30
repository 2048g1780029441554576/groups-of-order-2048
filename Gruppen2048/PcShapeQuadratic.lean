module

public import Gruppen2048.PcBlockCardShape
public import Gruppen2048.ClassTwo

/-!
# Zweiteilige Schichtfolgen in beliebiger Ordnung

Die Klassifikation der Gruppen mit Schichtfolge [d,k] durch quadratische
Abbildungen wird von der Ordnung 2048 gelöst. An die Stelle des Profils
eines Isomorphietyps tritt die Bedingung `HasShape`, die für jede Gruppe
sinnvoll ist. Der Fall k = 0 ist eingeschlossen.
-/

@[expose] public section

namespace Gruppen2048.PC

open Binary

/-- Jede Gruppe der konstruierten Familie hat die Schichtfolge [d,k]. -/
theorem twist_shape {d k : ℕ} (s : Family d k) : HasShape (Twist s) [d,k] := by
  -- Das nullte Glied ist die ganze Gruppe.
  have h0 : Nat.card (series (Twist s) 0) = 2 ^ ([d,k].drop 0).sum := by
    have hsum : ([d,k].drop 0).sum = d + k := by simp
    rw [hsum, series_zero, Subgroup.card_top, twist_card]
  -- Das erste Glied ist der Zielraum der quadratischen Abbildung.
  have h1 : Nat.card (series (Twist s) 1) = 2 ^ ([d,k].drop 1).sum := by
    have hsum : ([d,k].drop 1).sum = k := by simp
    rw [hsum]
    exact twist_first s (quad_span s)
  -- Ab dem zweiten Glied ist die Reihe trivial.
  have h2 : ∀ j : ℕ, Nat.card (series (Twist s) (j + 2)) =
      2 ^ ([d,k].drop (j + 2)).sum := by
    intro j
    have hsum : ([d,k].drop (j + 2)).sum = 0 := by simp
    have hbot : series (Twist s) (j + 2) = ⊥ :=
      series_stays (Nat.le_add_left 2 j) (twist_second s)
    rw [hsum, hbot, Subgroup.card_bot, pow_zero]
  intro i
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | j + 2 => exact h2 j

/-- Bei einer zweiteiligen Schichtfolge verschwindet das zweite Reihenglied. -/
theorem shape_two_second {G : Type} [Group G] {d k : ℕ} (hp : HasShape G [d,k]) :
    series G 2 = ⊥ := by
  have hcard : Nat.card (series G 2) = 1 := (hp 2).trans (by simp)
  have hsub : Subsingleton (series G 2) := (Nat.card_eq_one_iff_unique.mp hcard).1
  refine eq_bot_iff.mpr fun x hx => Subgroup.mem_bot.mpr ?_
  exact congrArg Subtype.val
    (Subsingleton.elim (⟨x, hx⟩ : series G 2) ⟨1, (series G 2).one_mem⟩)

/-- Jede endliche Gruppe mit Schichtfolge [d,k] ist zu einem Mitglied der
konstruierten Familie isomorph. -/
theorem twist_complete_shape {G : Type} [Group G] [Finite G] {d k : ℕ}
    (hp : HasShape G [d,k]) : ∃ s : Family d k, Nonempty (G ≃* Twist s) := by
  have he : series G 2 = ⊥ := shape_two_second hp
  have hc : Nat.card G = 2 ^ (d + k) := (shape_card hp).trans (by simp)
  have hk : Nat.card (series G 1) = 2 ^ k := (hp 1).trans (by simp)
  obtain ⟨C⟩ := coordinates_exist (d := d) (k := k) he hc hk
  obtain ⟨s, hs⟩ := quad_complete C.q (C.q_zero he) (C.q_polar he) (C.q_span he)
  obtain ⟨D, hD⟩ := twist_coordinates s
  refine ⟨s, conjugate_squares C D he (twist_second s) (LinearEquiv.refl _ _)
    (LinearEquiv.refl _ _) ?_⟩
  intro x
  exact congrFun (hs.symm.trans hD.symm) x

/-- Die Schichtfolge [d,k] kennzeichnet genau die Gruppen der Familie. -/
theorem shape_two_iff {G : Type} [Group G] [Finite G] {d k : ℕ} :
    HasShape G [d,k] ↔ ∃ s : Family d k, Nonempty (G ≃* Twist s) := by
  constructor
  · intro hp
    exact twist_complete_shape hp
  · rintro ⟨s, ⟨e⟩⟩
    exact shape_of_iso e.symm (twist_shape s)

/-- Die Isomorphietypen mit Schichtfolge [d,k] entsprechen den quadratischen
Abbildungen bis auf Basiswechsel in Quelle und Ziel. -/
theorem card_shaped_two {d k : ℕ} :
    Nat.card (ShapedTypes (2^(d+k)) [d,k]) = Nat.card (FormTypes d k) := by
  -- Jede Gruppe der Familie wird durch eine Gruppentafel dargestellt.
  have existsLaw (s : Family d k) :
      ∃ a : Law (2^(d+k)), Nonempty (Carrier a ≃* Twist s) := by
    have hc : Nat.card (Twist s) = 2^(d+k) := by rw [twist_card]
    have : Finite (Twist s) := Nat.finite_of_card_ne_zero
      (by rw [hc]; exact pow_ne_zero _ (by decide))
    exact represented (Twist s) hc
  choose law iso using existsLaw
  -- Gleiche Isomorphietypen bedeuten gleiche Klassen quadratischer Abbildungen.
  have key (s t : Family d k) :
      isoType (law s) = isoType (law t) ↔ formClass s = formClass t := by
    have hiso : Nonempty (Carrier (law s) ≃* Carrier (law t)) ↔
        Nonempty (Twist s ≃* Twist t) :=
      ⟨fun ⟨e⟩ => ⟨((iso s).some.symm.trans e).trans (iso t).some⟩,
        fun ⟨e⟩ => ⟨((iso s).some.trans e).trans (iso t).some.symm⟩⟩
    exact (isoType_eq_iff (law s) (law t)).trans
      (hiso.trans ((twist_iso_iff s t).trans (formClass_eq s t).symm))
  have hshape (s : Family d k) : HasShape (Carrier (law s)) [d,k] :=
    shape_of_iso (iso s).some.symm (twist_shape s)
  let f : FormTypes d k → ShapedTypes (2^(d+k)) [d,k] :=
    Quotient.lift (fun s => ⟨isoType (law s), law s, rfl, hshape s⟩)
      (fun s t hst => Subtype.ext ((key s t).mpr (Quotient.sound hst)))
  have hinj : Function.Injective f := by
    intro u v
    refine Quotient.inductionOn₂ u v ?_
    intro x y h
    exact (key x y).mp (congrArg Subtype.val h)
  have hsurj : Function.Surjective f := by
    rintro ⟨_, a, rfl, ha⟩
    have : Finite (Carrier a) := Nat.finite_of_card_ne_zero
      (by rw [shape_card ha]; exact pow_ne_zero _ (by decide))
    obtain ⟨s, ⟨e⟩⟩ := twist_complete_shape ha
    exact ⟨formClass s, Subtype.ext
      ((isoType_eq_iff (law s) a).mpr ⟨(iso s).some.trans e.symm⟩)⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm

end Gruppen2048.PC
