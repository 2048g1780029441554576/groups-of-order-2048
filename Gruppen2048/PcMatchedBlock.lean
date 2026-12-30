module

public import Gruppen2048.PcPairwiseMatch
public import Gruppen2048.PcLabelMatchSound

/-! Die Zahl der Klassen liefert bei vollständiger Abdeckung durch ebenso
viele Codes bereits die paarweise Trennung. -/

@[expose] public section

namespace Gruppen2048.PC

open Mark

variable {p : List ℕ} {k : ℕ} {rs : Code} {cs : List Code}
    {t : Code → ℕ → Bool} {gs : Moves} {rows : List (List ℕ)}

theorem distinct_of_count
    (hc : ∀ {G : Type} [Group G] [Finite G], HasShape G (p ++ [k]) →
      HasCode (G ⧸ series G p.length) rs → ∃ ss ∈ cs, HasCode G ss)
    (hn : ∃ bs, BasisBlock p k rs bs ∧ bs.length = cs.length) :
    cs.Pairwise (DistinctAt (p ++ [k])) := by
  obtain ⟨bs,hb,hl⟩ := hn
  exact pairwise_of_matching (M := LabelMatches p k)
    (by simpa only [labels, List.length_map] using hl) hb.distinct
    (hb.match_total hc) LabelMatches.diagonal LabelMatches.separate

namespace TwoTwoThree

theorem piece_of_count (hm : Marked p rs gs) (hr : Ready p t rs) (hpos : 0 < p.length)
    (hcover : FlagCoverAt p k rs rows) (hw : LayerRows t k rs rows cs)
    {n : ℕ} (hn : ∃ bs, BasisBlock p k rs bs ∧ bs.length = n)
    (hl : cs.length = n) : Piece p k rs cs := by
  apply piece_of_grow hm hr hpos hcover hw
  apply layerBlock_of_rows hm.sound hpos hr hw
  refine distinct_of_count (rs := rs) ?_ (hl.symm ▸ hn)
  intro G _ _ hg hparent
  obtain ⟨ds,hd,hds⟩ := hcover hg hparent
  obtain ⟨ss,hss,row⟩ := hw.forward hd
  exact ⟨ss,hss,code_of_basis hm hr hpos row hg hds⟩

end TwoTwoThree

end Gruppen2048.PC
