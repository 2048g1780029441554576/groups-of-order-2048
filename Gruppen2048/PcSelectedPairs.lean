module

public import Gruppen2048.PcPacked

/-!
# Teilmengen der geprüften Paarsummen

Ein Filter darf beliebige Paare auslassen. Jede verbleibende Zeile ist eine
Summe geprüfter Paare. Ob das Ergebnis sämtliche benötigten Übergänge
enthält, prüfen die Zertifikate der Bahnen und der Wege separat.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark

theorem lineAction_selected {H : Type} [Group H] {rs : Code} {xs : List H}
    {p : List ℕ} {t : Code → ℕ → Bool} {g pre ws : Images}
    {qs ps : List LinePair} {vs : List ℕ} {f : LinePair → Bool} (hp : Presents rs xs)
    (hr : Ready p t rs) (hv : viable rs t = vs)
    (hg : quickMap rs rs g pre = true)
    (hm : packedCheck rs g ws qs = true)
    (ht : qs.all (fun q => vs.contains q.1) = true)
    (hs : (pairSums qs).filter f = ps) :
    LineAction rs g ps := by
  subst vs
  subst ps
  obtain ⟨him,hcov⟩ := quickMap_sound (show Realizes rs from ⟨H,_,xs,hp⟩) hr.1 hg
  have hq := presents_substW hp rfl him hcov
  simp only [List.all_eq_true, List.contains_iff_mem] at ht
  have hbase := fun q h => packedCheck_models hp hq hr.1 hm q h (List.mem_filter.mp (ht q h)).1
  apply lineAction_of_pairModels hp
  intro q hmem
  exact pairSums_models hp hq hr.1 qs hbase q (List.mem_filter.mp hmem).1

end Gruppen2048.PC.Mark
