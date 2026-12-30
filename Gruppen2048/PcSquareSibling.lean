module

public import Gruppen2048.PcSquareTransport
public import Gruppen2048.PcLayerMany

/-!
# Vergleich zweier zentraler Erweiterungen

Die Projektion des ersten Codes hat einen durch die Reihe bestimmten Kern.
Daher induzieren beide Markierungen Koordinaten auf demselben Quotienten.
-/

@[expose] public section

namespace Gruppen2048.PC

theorem LayerRow.squareChange {G H : Type} [Group G] [Group H]
    {e r s : Code} {xs ys : List G} {us : List H} {bs cs : List ℕ}
    {k : ℕ} {t : Code → ℕ → Bool}
    (hr : LayerRow t k e bs r) (hs : LayerRow t k e cs s)
    (hu : Presents e us) (hh : HasShape H [e.length])
    (hready : Ready [e.length] t e) (hx : Presents r xs) (hy : Presents s ys)
    (ht : (List.range' e.length k).all (terminal r) = true)
    (hm : ∀ i < 2 ^ e.length, ∀ j < 2 ^ e.length, mul e i j = i ^^^ j) :
    ∃ (π : G →* H) (f : ℕ → ℕ), Function.Surjective π ∧ Nat.card π.ker = 2 ^ k ∧
      HasShape G ([e.length] ++ [k]) ∧ (xs.take e.length).map π = us ∧
      (xs.drop e.length).map π = List.replicate k 1 ∧
      SquareTransport e.length r s f ∧ ∀ i < 2 ^ e.length,
        word ((xs.take e.length).map π) (f i) = word ((ys.take e.length).map π) i := by
  have : Finite G := hx.finite
  obtain ⟨K, _, hk, hc⟩ := hr.sound hu hh (by simp) hready
  obtain ⟨a⟩ := hc.equiv (show HasCode G r from ⟨xs,hx⟩)
  have hg := hk.iso a
  obtain ⟨π,hπ,hn,hmap,_⟩ := hu.layer_projection hx hr.size hr.proj
  obtain ⟨hp,hdrop⟩ := hu.layer_mark hx hr.size hr.proj hg hh π hπ hn
  obtain ⟨hq,_⟩ := hu.layer_mark hy hs.size hs.proj hg hh π hπ hn
  obtain ⟨f,hf,hw⟩ := square_transport π hx hy hr.bound hs.bound hr.size hs.size
    ht rfl hm hp hq hdrop
  exact ⟨π,f,hπ,hn,hg,hmap,hdrop,hf,hw⟩

end Gruppen2048.PC
