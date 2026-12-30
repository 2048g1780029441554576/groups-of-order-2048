module

public import Gruppen2048.PcLayerLine
public import Gruppen2048.PcLastLayer

/-!
# Prüfung einer letzten Schicht durch eindimensionale Quotienten

Die Projektion nach H bildet das Reihenglied an der Stelle der neuen
Schicht auf die Eins ab. Wäre dieses Reihenglied kleiner als der Kern,
so enthielte eine Hyperebene des Kerns das ganze Reihenglied. Im
zugehörigen Quotienten bliebe dann keine neue Schicht übrig.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Ein Quotient nach einem Normalteiler in der letzten Schicht ändert
nur deren Größe. Der Fall l = 0 ist eingeschlossen. -/
theorem HasShape.layer_factor {G : Type} [Group G] [Finite G] {p : List ℕ}
    {k l : ℕ} {N : Subgroup G} [N.Normal] (hg : HasShape G (p ++ [k]))
    (hle : N ≤ series G p.length) (hN : Nat.card N * 2 ^ l = 2 ^ k) :
    HasShape (G ⧸ N) (p ++ [l]) := by
  intro i
  rcases Nat.lt_or_ge p.length i with hi | hi
  · have hend := series_stays (Nat.succ_le_of_lt hi) hg.last_layer.2
    have hb : series (G ⧸ N) i = ⊥ :=
      (series_quotient_eq_bot_iff N i).mpr (hend.le.trans bot_le)
    have hlen : (p ++ [l]).length ≤ i := by
      rw [List.length_append, List.length_singleton]
      exact hi
    rw [hb, Subgroup.card_bot, sum_drop_of_length_le _ _ hlen, pow_zero]
  · have h := series_quotient_card_mul (hle.trans (series_antitone hi))
    rw [hg i, sum_drop_append_singleton p k i hi, pow_add, ← hN,
      Nat.mul_comm (Nat.card N), ← Nat.mul_assoc] at h
    rw [sum_drop_append_singleton p l i hi, pow_add]
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h

/-- Die ganze elementarabelsche zentrale Schicht tritt genau dann auf,
wenn jede Projektion auf einen eindimensionalen Rest des Kerns das
Profil um eine Eins verlängert. -/
theorem HasShape.layer_test {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
    {p : List ℕ} {k : ℕ} (hh : HasShape H p) (π : G →* H) (hπ : Function.Surjective π)
    (hk : Nat.card π.ker = 2^k) (hz : ∀ x ∈ π.ker, x^2 = 1 ∧ x ∈ Subgroup.center G) :
    HasShape G (p ++ [k]) ↔ ∀ (N : Subgroup G) (_ : N.Normal), N ≤ π.ker →
      Nat.card N * 2 = Nat.card π.ker → HasShape (G ⧸ N) (p ++ [1]) := by
  constructor
  · intro hg N _ hle hN
    exact hg.layer_factor (hle.trans (hg.layer_ker_eq hh π hπ hk).le) (hN.trans hk)
  · intro h
    apply (hh.layer_iff π hπ hk hz).mpr
    have hm : series G p.length ≤ π.ker :=
      (Subgroup.map_eq_bot_iff _).mp ((series_map π hπ p.length).trans (hh.series_eq_bot le_rfl))
    by_contra hne
    obtain ⟨N,hn,hN,hNK,hcard⟩ := exists_layer_line hz (lt_of_le_not_ge hm hne)
    have htwo := (h N hn hNK hcard).last.1
    rw [(series_quotient_eq_bot_iff N _).mpr hN, Subgroup.card_bot] at htwo
    omega

end Gruppen2048.PC
