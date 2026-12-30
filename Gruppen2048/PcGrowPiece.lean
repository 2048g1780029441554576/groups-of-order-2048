module

public import Gruppen2048.PcGrowStep
public import Gruppen2048.Pc22331BaseTools

/-! Die schrittweise Abdeckung genügt für eine vollständige Verzweigung
über eine einzelne Elterngruppe. -/

@[expose] public section

namespace Gruppen2048.PC.TwoTwoThree

open Mark

theorem piece_of_grow {p : List ℕ} {t : Code → ℕ → Bool} {rs : Code} {gs : Moves}
    {k : ℕ} {rows : List (List ℕ)} {cs : List Code}
    (hm : Marked p rs gs) (hr : Ready p t rs) (hpos : 0 < p.length)
    (hcover : FlagCoverAt p k rs rows) (hw : LayerRows t k rs rows cs)
    (hblock : LayerBlock p k rs cs) : Piece p k rs cs where
  cover := by
    intro G _ _ hg hparent
    obtain ⟨ds,hd,hds⟩ := hcover hg hparent
    obtain ⟨ss,hss,row⟩ := hw.forward hd
    exact ⟨ss,hss,code_of_basis hm hr hpos row hg hds⟩
  ready := by
    intro s hmem
    obtain ⟨_,_,row⟩ := hw.backward hmem
    obtain ⟨H,_,hh,xs,hp⟩ := hm.sound
    obtain ⟨G,_,hg,ys,hq⟩ := row.sound hp hh hpos hr
    -- Die Länge des Elterncodes ist die Summe der Schichtdimensionen.
    have hlen : rs.length = p.sum := by
      have heq := hh 0
      rw [series_zero, Subgroup.card_top, hp.card, List.drop_zero] at heq
      exact Nat.pow_right_injective (by decide : 2 ≤ 2) heq
    rw [← hlen]
    exact layer_ready hp hh hq hg row.bound row.size row.proj
  sound := by
    intro s hmem
    obtain ⟨_,_,row⟩ := hw.backward hmem
    obtain ⟨H,_,hh,xs,hp⟩ := hm.sound
    exact row.sound hp hh hpos hr
  block := hblock

end Gruppen2048.PC.TwoTwoThree
