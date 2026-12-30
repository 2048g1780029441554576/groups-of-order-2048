module

public import Gruppen2048.PcSevenStage
public import Gruppen2048.PcSevenReduce
public import Gruppen2048.PcRoutes

/-! Masken der letzten Schicht für das Profil [2,2,2,1,1,1,2]. -/

@[expose] public section

namespace Gruppen2048.PC.SevenLast

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

theorem reduced : Stage [2,2,2,1,1,1,2] (growsLayer 9 2) finalCodes := by
  have hs : ∀ r ∈ (List.range 768).map at11, Realizes r := by
    intro r hr
    rw [at11_all] at hr
    obtain ⟨G,_,_,hp⟩ := stage11.sound _ hr
    exact ⟨G,_,hp⟩
  have hc := Batch.cross_of_quick reduce_quick hs
  rw [final_eq]
  refine ⟨Batch.exhausts hc ?_ hs,?_,?_⟩
  · rw [at11_all]
    exact stage11.cover
  · intro r hr
    exact stage11.ready r (at11_all ▸ Batch.subset hc hr)
  · intro r hr
    exact stage11.sound r (at11_all ▸ Batch.subset hc hr)

theorem upper : profileCount [2,2,2,1,1,1,2] ≤ 136 := reduced.count_le

end Gruppen2048.PC.SevenLast
