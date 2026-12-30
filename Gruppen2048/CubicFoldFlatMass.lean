module

public import Gruppen2048.CubicFoldFlatOrbit
public import Gruppen2048.CubicFoldFlatCard

/-! Die Häufigkeiten der drei Fälle folgen aus den Anzahlen der
Unterräume in den Dimensionen d und d+1. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold.Flat

variable {d e r : ℕ}

noncomputable def formCodec (d : ℕ) : Covec d ≃ₗ[F] Vec d :=
  LinearEquiv.ofFinrankEq _ _ (finrank_covec.trans (Interval.finrank_vec_frames d).symm)

abbrev RankSet (d r : ℕ) := {L : Submodule F (Target d) // Module.finrank F L = r}

theorem flat_card (d r : ℕ) (h : r ≤ 5) :
    Nat.card {L : RankSet d r // flat L.val} = number d r := by
  let := covec_finite d
  let a := Equiv.subtypeSubtypeEquivSubtypeInter
    (fun L : Submodule F (Target d) => Module.finrank F L = r) flat
  exact (Nat.card_congr (a.trans (flatEquiv d r))).trans
    (card_eq (formCodec d) ((min_le_left r d).trans h))

theorem split_card (d r : ℕ) (h : r ≤ 5) :
    Nat.card {L : RankSet d (r+1) // splitOff L.val} = number d r := by
  let := covec_finite d
  let a := Equiv.subtypeSubtypeEquivSubtypeInter
    (fun L : Submodule F (Target d) => Module.finrank F L = r+1) splitOff
  exact (Nat.card_congr (a.trans (splitEquiv d r))).trans
    (card_eq (formCodec d) ((min_le_left r d).trans h))

theorem rank_card (d r : ℕ) (h : r ≤ 5) :
    Nat.card (RankSet d r) = number (d+1) r := by
  let := target_finite d
  exact card_eq (targetCodec d) ((min_le_left r (d+1)).trans h)

def combine (d r a b c : ℕ) : ℕ :=
  number d (r+1) * a + number d r * b +
    (number (d+1) (r+1) - number d (r+1) - number d r) * c

theorem rank_sum {a b c : ℕ} (h : r+1 ≤ 5)
    (ha : ∀ L : RankSet d (r+1), flat L.val → highPart 1 e L.val = a)
    (hb : ∀ L : RankSet d (r+1), splitOff L.val → highPart 1 e L.val = b)
    (hc : ∀ L : RankSet d (r+1), ¬ flat L.val → ¬ splitOff L.val → highPart 1 e L.val = c) :
    byRank (highPart (1 : First d) e) (r+1) = combine d r a b c := by
  let := sub_finite d
  let := Fintype.ofFinite (RankSet d (r+1))
  rw [byRank_eq]
  have hs := three_sum (fun L : RankSet d (r+1) => highPart 1 e L.val)
    (fun L => flat L.val) (fun L => splitOff L.val) a b c
    (fun L hf ht => not_flat_of_splitOff L.val ht hf) ha hb hc
  rw [flat_card d (r+1) h,split_card d r (by omega),rank_card d (r+1) h] at hs
  exact hs

theorem rank_one (d e : ℕ) : byRank (highPart (1 : First d) e) 1 = 0 := by
  let := sub_finite d
  let := Fintype.ofFinite (RankSet d 1)
  rw [byRank_eq]
  exact Finset.sum_eq_zero fun L _ => ite_eq_left L.property

end Gruppen2048.Binary.Third.Pairing.Fold.Flat
