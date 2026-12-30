module

public import Gruppen2048.PcLayerStage
public import Gruppen2048.PcShowCheck

/-! Die ausführbaren Prüfungen für jede Zeile liefern alle Daten einer Verzweigung. -/

@[expose] public section

namespace Gruppen2048.PC

theorem LayerRow.of_check {test : Code → ℕ → Bool} {rs ss : Code} {k : ℕ}
    {bs : List ℕ} {ps : List (ℕ × List ℕ)}
    (hb : Bounded rs) (he : bs.length = k)
    (ht : (combos bs).tail.all (test rs) = true) (h : showCheck rs ss bs ps = true) :
    LayerRow test k rs bs ss := by
  obtain ⟨hl,hm,hs,hn⟩ := showCheck_info h
  subst k
  exact ⟨rfl,hn,ht,showCheck_sound hb h,hs,hl,hm⟩

theorem LayerBranch.of_palette {test : Code → ℕ → Bool} {rs : Code} {k : ℕ}
    {vs : List ℕ} {ps : List (List ℕ)} {cs : List Code} (c : Palette)
    (hv : viable rs test = vs) (hc : c.check k vs = true) (hp : c.choices k vs = ps)
    (hs : LayerRows test k rs ps cs) : LayerBranch test k rs cs := by
  exact ⟨c, by rw [hv]; exact hc, by rw [hv,hp]; exact hs⟩

end Gruppen2048.PC
