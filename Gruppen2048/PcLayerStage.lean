module

public import Gruppen2048.PcLayerRows
public import Gruppen2048.PcLayerReady

/-!
# Stufen für eine mehrdimensionale neue Schicht

Der Endabschnitt der Normalwörter liefert bei jedem ausgewählten Code
den nächsten Wachstumstest. So lässt sich die Verzweigung wiederholen.
-/

@[expose] public section

namespace Gruppen2048.PC

theorem Stage.layers {p : List ℕ} {test : Code → ℕ → Bool} {cs ds : List Code} {k : ℕ}
    (h : Stage p test cs) (hpos : 0 < p.length) (hc : LayerChecked test k cs ds) :
    Stage (p ++ [k]) (growsLayer p.sum k) ds where
  cover := h.layer_cover hpos hc
  sound := by
    intro ss hs
    obtain ⟨rs,hr,bs,row⟩ := hc.backward hs
    obtain ⟨H,_,hh,xs,hp⟩ := h.sound _ hr
    exact row.sound hp hh hpos (h.ready _ hr)
  ready := by
    intro ss hs
    obtain ⟨rs,hr,bs,row⟩ := hc.backward hs
    obtain ⟨H,_,hh,xs,hp⟩ := h.sound _ hr
    obtain ⟨G,_,hg,ys,hq⟩ := row.sound hp hh hpos (h.ready _ hr)
    have hlen : rs.length = p.sum := by
      have he := hh 0
      rw [series_zero, Subgroup.card_top, hp.card, List.drop_zero] at he
      exact Nat.pow_right_injective (by decide : 2 ≤ 2) he
    rw [← hlen]
    exact layer_ready hp hh hq hg row.bound row.size row.proj

end Gruppen2048.PC
