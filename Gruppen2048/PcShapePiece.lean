module

public import Gruppen2048.PcShapeSeparation
public import Gruppen2048.PcMatchedJoin
public import Gruppen2048.PcPieceRun

/-! Eine vollständige Zwischenstufe über einer einzigen Elterngruppe. Die
Kardinalität aller Isomorphietypen des Profils liefert die Trennung. -/

@[expose] public section

namespace Gruppen2048.PC.TwoTwoThree

open Mark

theorem piece_of_shape_count {p : List ℕ} {k m n : ℕ} {rs : Code} {cs : List Code}
    {t : Code → ℕ → Bool} {gs : Moves} {rows : List (List ℕ)}
    (hst : Stage p t [rs]) (hm : Marked p rs gs) (hr : Ready p t rs) (hpos : 0 < p.length)
    (hc : FlagCoverAt p k rs rows) (hw : LayerRows t k rs rows cs)
    (hn : Nat.card (ShapedTypes m (p ++ [k])) = n) (hl : cs.length = n) :
    Piece p k rs cs := by
  apply piece_of_grow hm hr hpos hc hw
  apply layerBlock_of_rows hm.sound hpos hr hw
  refine distinct_of_shape_count ?_ (hn.trans hl.symm)
  intro G _ _ hg
  obtain ⟨r,hr',hp⟩ := hst.cover _ hg.layer_parent
  have he : r = rs := List.mem_singleton.mp hr'
  subst r
  obtain ⟨bs,hb,hb'⟩ := hc hg hp
  obtain ⟨ss,hs,row⟩ := hw.forward hb
  exact ⟨ss,hs,code_of_basis hm hr hpos row hg hb'⟩

end Gruppen2048.PC.TwoTwoThree
