module

public import Gruppen2048.PcSecondLine

/-!
# Zentrale Erweiterungen um eine ganze letzte Schicht

Beim Übergang von einem Profil `p` zu `p ++ [k]` wird die Ordnung jedes
Reihengliedes bis zum Index `p.length` mit `2 ^ k` multipliziert. Für eine
zentrale Erweiterung mit elementarabelschem Kern dieser Ordnung ist daher
genau zu prüfen, ob der Kern im Glied mit Index `p.length` enthalten ist.
Die Aussagen gelten auch für `k = 0` und für das leere Elternprofil.
-/

@[expose] public section

namespace Gruppen2048.PC

variable {G H : Type} [Group G] [Group H] {p : List ℕ} {k : ℕ}

/-- Größe und Ende der Reihe aus dem letzten Profileintrag. -/
theorem HasShape.last_layer (hg : HasShape G (p ++ [k])) :
    Nat.card (series G p.length) = 2 ^ k ∧ series G (p.length + 1) = ⊥ := by
  constructor
  · rw [hg p.length, sum_drop_append_singleton p k p.length le_rfl,
      sum_drop_of_length_le p p.length le_rfl, zero_add]
  · exact hg.series_eq_bot (by simp)

variable [Finite G]

/-- Der Quotient nach der letzten Schicht hat das Elternprofil. -/
theorem HasShape.layer_parent (hg : HasShape G (p ++ [k])) :
    HasShape (G ⧸ series G p.length) p := by
  intro i
  rcases Nat.lt_or_ge p.length i with hi | hi
  · have hb : series (G ⧸ series G p.length) i = ⊥ :=
      (series_quotient_eq_bot_iff _ i).mpr (series_antitone hi.le)
    rw [hb, Subgroup.card_bot, sum_drop_of_length_le p i hi.le, pow_zero]
  · have h := series_quotient_card_mul (series_antitone (G := G) hi)
    rw [hg.last_layer.1, hg i, sum_drop_append_singleton p k i hi, pow_add] at h
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos k) h

/-- Stimmen beide Profile, ist der Kern durch die Reihe eindeutig bestimmt. -/
theorem HasShape.layer_ker_eq (hg : HasShape G (p ++ [k])) (hh : HasShape H p)
    (π : G →* H) (hπ : Function.Surjective π) (hk : Nat.card π.ker = 2 ^ k) :
    π.ker = series G p.length := by
  have hle : series G p.length ≤ π.ker :=
    (Subgroup.map_eq_bot_iff _).mp ((series_map π hπ p.length).trans (hh.series_eq_bot le_rfl))
  exact (Subgroup.eq_of_le_of_card_ge hle (hk.trans hg.last_layer.1.symm).le).symm

/-- Insbesondere ist das Bild der Projektion isomorph zum Elternquotienten. -/
theorem HasShape.layer_parent_equiv (hg : HasShape G (p ++ [k])) (hh : HasShape H p)
    (π : G →* H) (hπ : Function.Surjective π) (hk : Nat.card π.ker = 2 ^ k) :
    Nonempty ((G ⧸ series G p.length) ≃* H) :=
  ⟨(QuotientGroup.quotientMulEquivOfEq (hg.layer_ker_eq hh π hπ hk).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective π hπ)⟩

/-- Die Einbettung des Kerns in das letzte Glied und das Verschwinden
des folgenden Gliedes liefern das verlängerte Profil. -/
theorem HasShape.layer_of_quotient {N : Subgroup G} [N.Normal]
    (hq : HasShape (G ⧸ N) p) (hN : Nat.card N = 2 ^ k) (hle : N ≤ series G p.length)
    (hend : series G (p.length + 1) = ⊥) : HasShape G (p ++ [k]) := by
  intro i
  rcases Nat.lt_or_ge p.length i with hi | hi
  · have hb : series G i = ⊥ := series_stays hi hend
    have hlen : (p ++ [k]).length ≤ i := by
      rw [List.length_append, List.length_singleton]
      exact hi
    rw [hb, Subgroup.card_bot, sum_drop_of_length_le (p ++ [k]) i hlen, pow_zero]
  · have h := series_quotient_card_mul (hle.trans (series_antitone hi))
    rw [hq i, hN] at h
    rw [sum_drop_append_singleton p k i hi, pow_add]
    exact h.symm

/-- Eine zentrale Erweiterung mit elementarabelschem Kern der Ordnung
`2 ^ k` ergänzt das Profil genau dann um `k`, wenn das Glied mit Index
`p.length` den gesamten Kern enthält. -/
theorem HasShape.layer_iff [Finite H] (hh : HasShape H p)
    (π : G →* H) (hπ : Function.Surjective π) (hk : Nat.card π.ker = 2 ^ k)
    (hz : ∀ x ∈ π.ker, x ^ 2 = 1 ∧ x ∈ Subgroup.center G) :
    HasShape G (p ++ [k]) ↔ π.ker ≤ series G p.length := by
  constructor
  · intro hg
    exact (hg.layer_ker_eq hh π hπ hk).le
  · intro hle
    have hq : HasShape (G ⧸ π.ker) p :=
      hh.iso (QuotientGroup.quotientKerEquivOfSurjective π hπ).symm
    have hm : series G p.length ≤ π.ker :=
      (series_quotient_eq_bot_iff _ _).mp (hq.series_eq_bot le_rfl)
    apply hq.layer_of_quotient hk hle
    exact (series_succ_eq_bot_iff _).mpr
      ⟨fun x hx => (hz x (hm hx)).1, fun {x} hx => (hz x (hm hx)).2⟩

end Gruppen2048.PC
