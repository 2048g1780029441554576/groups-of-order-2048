module

public import Gruppen2048.PcVectorStage
public import Gruppen2048.PcPairLinear

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary Mark

/-- Ein simultanes Modell liefert Isomorphie der beiden Präsentationen. -/
theorem FixesCodes.of_packed {d : ℕ} {bs cs g pre ws : List ℕ} {rs : Code}
    (hr : Realizes rs) (hb : Bounded rs) (hl : bs.length = d) (hd : 0 < d)
    (hn : ∀ b ∈ bs, b ∈ normalBits rs)
    (hg : quickMap rs rs g pre = true)
    (hc : packedCheck rs g ws (unitPairs d bs cs) = true) :
    FixesCodes rs bs (bitMap d cs) := by
  obtain ⟨hm,hcov⟩ := quickMap_sound hr hb hg
  obtain ⟨H,_,xs,hp⟩ := hr
  have hq := presents_substW hp rfl hm hcov
  intro x G _
  obtain ⟨A,_,_,_,_,_,hw,_,_,hv,_⟩ := packedLinear hp hq hb hl hd hn hc x
  have h1 : HasCode A (liftCode rs (encode bs x)) := ⟨_,hw⟩
  have h2 : HasCode A (liftCode rs (encode bs (bitMap d cs x))) := ⟨_,hv⟩
  exact ⟨fun h => h1.iso (h2.equiv h).some, fun h => h2.iso (h1.equiv h).some⟩

end Gruppen2048.PC.Plane
