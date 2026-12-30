module

public import Gruppen2048.PcLayerSplit

/-! Eine unabhängige Liste von mehr als k Masken kann in keinem
k-dimensionalen Unterraum liegen. So genügt eine Färbung pro Basisvektor. -/

@[expose] public section

namespace Gruppen2048.PC

def splitBasis (k : ℕ) (vs : List ℕ) (ps : List (ℕ × Palette))
    (rows : List (List ℕ)) : Bool :=
  decide (combos (ps.map Prod.fst)).Nodup &&
  decide (k < ps.length) &&
  ps.all (fun q => splitPart k (vs.filter (· != q.1)) q.2 rows)

theorem splitBasis_sound {k : ℕ} {vs : List ℕ} {ps : List (ℕ × Palette)}
    {rows : List (List ℕ)} (h : splitBasis k vs ps rows = true) :
    BasisCover k vs rows := by
  simp only [splitBasis, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  intro b hz hs
  have miss : ∃ q ∈ ps, q.1 ∉ maskLines b := by
    by_contra hm
    have hc : ∀ a ∈ ps.map Prod.fst, a ∈ maskLines b := by
      intro a ha
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
      by_contra hh
      exact hm ⟨q,hq,hh⟩
    have hle := split_length_le h.1.1 (combos_subset (t := (List.finRange k).map b) hc)
    rw [combos_length, combos_length, List.length_map, List.length_map, List.length_finRange] at hle
    exact (Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide : 2 ≤ 2) h.1.2)) hle
  obtain ⟨q,hq,hm⟩ := miss
  refine splitPart_sound (h.2 q hq) b hz ?_
  intro a ha
  exact List.mem_filter.mpr ⟨hs _ ha,bne_iff_ne.mpr fun he => hm (he ▸ ha)⟩

end Gruppen2048.PC
