module

public import Gruppen2048.LayerOrbRank
public import Gruppen2048.LayerFrames5222

/-! Rangzeugen für die skalaren Kopplungen. Erzeugt mit LayerOrbWitness.py. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Pilot5222

open Orb

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192


theorem orbBound0 : Module.finrank F (allowed F0.frame.1) ≤ 2 := by
  exact certificate (n := 14) F0.frame.1 (fun x => Sparse.ev F0.rows x x)
    (fun x => F0.cr x x)
    ![(0, 0, 1),(0, 0, 2),(0, 0, 3),(1, 1, 1),(1, 1, 2),(2, 1, 2),(1, 2, 1),(1, 2, 2),(1, 4, 1),(1, 4, 2),(1, 8, 1),(1, 8, 2),(1, 16, 1),(1, 16, 2)]
    [16, 8, 128, 64, 512, 256, 2048, 1024, 8192, 4096, 5, 36, 4, 6]
    ![.inl (some 0,0),.inl (some 0,1),.inl (some 1,0),.inl (some 1,1),.inl (some 2,0),.inl (some 2,1),.inl (some 3,0),.inl (some 3,1),.inl (some 4,0),.inl (some 4,1),.inr (0,0),.inr (0,1),.inr (1,0),.inr (1,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms orbBound0

end Gruppen2048.Binary.Fourth.Layer.Pilot5222
