module

public import Gruppen2048.PcSquareSibling
public import Gruppen2048.PcSquareWeight

/-!
Eine Liste von Erweiterungscodes ist paarweise getrennt, wenn ihre
Quadratkennzahlen verschieden sind. Die Bedingung an das Endstück
wird für jeden Eintrag im Kern geprüft.
-/

@[expose] public section

namespace Gruppen2048.PC

theorem LayerRows.squareApart {H : Type} [Group H] {e : Code} {us : List H}
    {k : ℕ} {t : Code → ℕ → Bool} {bs : List (List ℕ)} {cs : List Code}
    (rows : LayerRows t k e bs cs) (hu : Presents e us) (hh : HasShape H [e.length])
    (hready : Ready [e.length] t e)
    (ht : cs.all (fun r => (List.range' e.length k).all (terminal r)) = true)
    (hm : ∀ i < 2 ^ e.length, ∀ j < 2 ^ e.length, mul e i j = i ^^^ j)
    (hd : (cs.map (qSignature e.length)).Nodup) : cs.Pairwise Apart := by
  have hp : cs.Pairwise (fun r s => qSignature e.length r ≠ qSignature e.length s) :=
    List.pairwise_map.mp hd
  refine hp.imp_of_mem ?_
  intro r s hr hs hne G _ hx hy
  obtain ⟨_,_,rr⟩ := rows.backward hr
  obtain ⟨_,_,rs⟩ := rows.backward hs
  obtain ⟨xs,hxs⟩ := hx
  obtain ⟨ys,hys⟩ := hy
  obtain ⟨_,_,_,_,_,_,_,hf,_⟩ := rr.squareChange rs hu hh hready hxs hys
    (List.all_eq_true.mp ht r hr) hm
  exact hne hf.signature

end Gruppen2048.PC
