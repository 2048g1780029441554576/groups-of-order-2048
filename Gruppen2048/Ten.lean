module

public import Gruppen2048.IndexNormalize
public import Gruppen2048.IndexModels
public import Gruppen2048.IndexWord

/-! Die fünf Normalformen bestimmen die Anzahl der Typen der Klasse 10. -/

@[expose] public section

namespace Gruppen2048

abbrev PairIndex := {p // p ∈ normalPairs}

theorem ten_of_models (f : PairIndex → Law 2048) (hf : ∀ p, HasPair (Carrier (f p)) p.val)
    (hi : Function.Injective (fun p => isoType (f p))) : classCount 10 = 5 := by
  let g : PairIndex → {t : T // height t = 10} :=
    fun p => ⟨isoType (f p), pair_height (f p) p.property (hf p)⟩
  have hb : Function.Bijective g := by
    refine ⟨fun _ _ h => hi (congrArg Subtype.val h), ?_⟩
    rintro ⟨t, ht⟩
    obtain ⟨l, rfl⟩ := Quotient.exists_rep t
    obtain ⟨x, hx⟩ := order_1024_of_height l ht
    have hn : ¬IsCyclic (Carrier l) := by
      intro hcyc
      have hh := (height_eleven_iff l).mpr hcyc
      change height (isoType l) = 10 at ht
      omega
    obtain ⟨p, hp, h⟩ := index_normalize (card_carrier l) hn x hx
    let j : PairIndex := ⟨p, hp⟩
    exact ⟨j, Subtype.ext ((isoType_eq_iff _ _).mpr
      (same_pair_iso (card_carrier (f j)) (card_carrier l) (hf j) h))⟩
  unfold classCount
  rw [← Nat.card_congr (Equiv.ofBijective g hb)]
  change Nat.card {p // p ∈ normalPairs} = 5
  rw [Nat.card_congr (Equiv.subtypeEquivRight
    (fun p => (List.mem_toFinset (a := p) (l := normalPairs)).symm))]
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  decide

theorem count_ten : classCount 10 = 5 := by
  obtain ⟨f, hf, hi⟩ := index_models
  exact ten_of_models f hf hi

set_option maxRecDepth 8192 in
theorem profile_ten : profileCount [2,1,1,1,1,1,1,1,1,1] = 5 := by
  have he : remaining 10 = [[2,1,1,1,1,1,1,1,1,1]] := by decide +kernel
  have h := count_ten
  rw [sum_remaining 10 (by decide), he, List.map_singleton, List.sum_singleton] at h
  exact h

end Gruppen2048
