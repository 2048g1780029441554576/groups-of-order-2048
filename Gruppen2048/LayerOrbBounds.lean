module

public import Gruppen2048.LayerOrbRank
public import Gruppen2048.LayerFrames5222

/-! Rangzeugen für die skalaren Kopplungen. Erzeugt mit LayerOrbWitness.py. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Pilot5222

open Orb

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192


theorem orbBound1 : Module.finrank F (allowed F1.frame.1) ≤ 2 := by
  exact certificate (n := 14) F1.frame.1 (fun x => Sparse.ev F1.rows x x)
    (fun x => F1.cr x x)
    ![(0, 0, 1),(0, 0, 2),(0, 0, 3),(1, 1, 1),(1, 1, 2),(2, 1, 2),(1, 2, 1),(1, 2, 2),(1, 4, 1),(1, 4, 2),(1, 8, 1),(1, 8, 2),(1, 16, 1),(1, 16, 2)]
    [48, 8, 128, 64, 512, 256, 2048, 1024, 8192, 4096, 5, 36, 4, 6]
    ![.inl (none,0),.inl (some 0,1),.inl (some 1,0),.inl (some 1,1),.inl (some 2,0),.inl (some 2,1),.inl (some 3,0),.inl (some 3,1),.inl (some 4,0),.inl (some 4,1),.inr (0,0),.inr (0,1),.inr (1,0),.inr (1,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


theorem orbBound2 : Module.finrank F (allowed F2.frame.1) ≤ 2 := by
  exact certificate (n := 14) F2.frame.1 (fun x => Sparse.ev F2.rows x x)
    (fun x => F2.cr x x)
    ![(0, 0, 1),(0, 0, 2),(0, 0, 3),(1, 1, 1),(1, 1, 2),(1, 2, 1),(1, 2, 2),(2, 2, 2),(1, 4, 1),(1, 4, 2),(1, 8, 1),(1, 8, 2),(1, 16, 1),(1, 16, 2)]
    [16, 8, 64, 32, 512, 256, 2048, 1024, 8192, 4096, 5, 132, 4, 6]
    ![.inl (none,0),.inl (none,1),.inl (some 1,0),.inl (some 1,1),.inl (some 2,0),.inl (some 2,1),.inl (some 3,0),.inl (some 3,1),.inl (some 4,0),.inl (some 4,1),.inr (0,0),.inr (0,1),.inr (1,0),.inr (1,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


theorem orbBound3 : Module.finrank F (allowed F3.frame.1) ≤ 2 := by
  exact certificate (n := 14) F3.frame.1 (fun x => Sparse.ev F3.rows x x)
    (fun x => F3.cr x x)
    ![(0, 0, 1),(0, 0, 2),(0, 0, 3),(1, 1, 1),(1, 1, 2),(2, 1, 2),(1, 2, 1),(1, 2, 2),(1, 4, 1),(1, 4, 2),(1, 8, 1),(1, 8, 2),(1, 16, 1),(1, 16, 2)]
    [640, 16, 8, 128, 64, 256, 2048, 1024, 8192, 4096, 5, 36, 4, 6]
    ![.inl (none,0),.inl (some 0,0),.inl (some 0,1),.inl (some 1,0),.inl (some 1,1),.inl (some 2,1),.inl (some 3,0),.inl (some 3,1),.inl (some 4,0),.inl (some 4,1),.inr (0,0),.inr (0,1),.inr (1,0),.inr (1,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


theorem orbBound4 : Module.finrank F (allowed F4.frame.1) ≤ 2 := by
  exact certificate (n := 14) F4.frame.1 (fun x => Sparse.ev F4.rows x x)
    (fun x => F4.cr x x)
    ![(0, 0, 1),(0, 0, 2),(0, 0, 3),(1, 1, 1),(1, 1, 2),(1, 2, 1),(1, 2, 2),(2, 2, 2),(1, 4, 1),(1, 4, 2),(1, 8, 1),(1, 8, 2),(1, 16, 1),(1, 16, 2)]
    [528, 8, 16, 64, 32, 256, 2048, 1024, 8192, 4096, 5, 132, 4, 6]
    ![.inl (none,0),.inl (none,1),.inl (some 0,0),.inl (some 1,0),.inl (some 1,1),.inl (some 2,1),.inl (some 3,0),.inl (some 3,1),.inl (some 4,0),.inl (some 4,1),.inr (0,0),.inr (0,1),.inr (1,0),.inr (1,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


theorem orbBound5 : Module.finrank F (allowed F5.frame.1) ≤ 2 := by
  exact certificate (n := 14) F5.frame.1 (fun x => Sparse.ev F5.rows x x)
    (fun x => F5.cr x x)
    ![(0, 0, 1),(0, 0, 2),(0, 0, 3),(1, 1, 1),(1, 1, 2),(1, 2, 1),(1, 2, 2),(2, 3, 2),(1, 4, 1),(1, 4, 2),(1, 8, 1),(1, 8, 2),(1, 16, 1),(1, 16, 2)]
    [2560, 40, 16, 8, 64, 512, 256, 1024, 8192, 4096, 5, 132, 4, 6]
    ![.inl (none,0),.inl (none,1),.inl (some 0,0),.inl (some 0,1),.inl (some 1,0),.inl (some 2,0),.inl (some 2,1),.inl (some 3,1),.inl (some 4,0),.inl (some 4,1),.inr (0,0),.inr (0,1),.inr (1,0),.inr (1,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


theorem orbBound6 : Module.finrank F (allowed F6.frame.1) ≤ 2 := by
  exact certificate (n := 14) F6.frame.1 (fun x => Sparse.ev F6.rows x x)
    (fun x => F6.cr x x)
    ![(0, 0, 1),(0, 0, 2),(0, 0, 3),(1, 1, 1),(1, 1, 2),(2, 1, 2),(1, 2, 1),(1, 2, 2),(1, 4, 1),(1, 4, 2),(1, 8, 1),(1, 8, 2),(1, 16, 1),(1, 16, 2)]
    [192, 112, 24, 40, 768, 256, 3072, 1024, 12288, 4096, 5, 36, 4, 6]
    ![.inl (none,0),.inl (none,1),.inl (some 0,0),.inl (some 0,1),.inl (some 2,0),.inl (some 2,1),.inl (some 3,0),.inl (some 3,1),.inl (some 4,0),.inl (some 4,1),.inr (0,0),.inr (0,1),.inr (1,0),.inr (1,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


theorem orbBound7 : Module.finrank F (allowed F7.frame.1) ≤ 2 := by
  exact certificate (n := 14) F7.frame.1 (fun x => Sparse.ev F7.rows x x)
    (fun x => F7.cr x x)
    ![(0, 0, 1),(0, 0, 2),(0, 0, 3),(1, 1, 1),(1, 1, 2),(2, 1, 2),(1, 2, 1),(1, 2, 2),(1, 4, 1),(1, 4, 2),(1, 8, 1),(1, 8, 2),(1, 16, 1),(1, 16, 2)]
    [176, 48, 8, 64, 512, 256, 2048, 1024, 8192, 4096, 5, 36, 4, 6]
    ![.inl (none,0),.inl (some 0,0),.inl (some 0,1),.inl (some 1,1),.inl (some 2,0),.inl (some 2,1),.inl (some 3,0),.inl (some 3,1),.inl (some 4,0),.inl (some 4,1),.inr (0,0),.inr (0,1),.inr (1,0),.inr (1,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


theorem orbBound8 : Module.finrank F (allowed F8.frame.1) ≤ 2 := by
  exact certificate (n := 14) F8.frame.1 (fun x => Sparse.ev F8.rows x x)
    (fun x => F8.cr x x)
    ![(0, 0, 1),(0, 0, 2),(0, 0, 3),(1, 1, 1),(1, 1, 2),(2, 1, 2),(1, 2, 1),(2, 2, 1),(1, 4, 1),(2, 5, 2),(1, 8, 1),(2, 9, 2),(1, 16, 1),(2, 17, 2)]
    [192, 10992, 24, 10784, 128, 256, 512, 1024, 2048, 4096, 8192, 5, 10788, 6]
    ![.inl (none,0),.inl (none,1),.inl (some 0,0),.inl (some 0,1),.inl (some 1,1),.inl (some 2,0),.inl (some 2,1),.inl (some 3,0),.inl (some 3,1),.inl (some 4,0),.inl (some 4,1),.inr (0,0),.inr (0,1),.inr (1,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


theorem orbBound9 : Module.finrank F (allowed F9.frame.1) ≤ 2 := by
  exact certificate (n := 14) F9.frame.1 (fun x => Sparse.ev F9.rows x x)
    (fun x => F9.cr x x)
    ![(0, 0, 1),(0, 0, 2),(0, 0, 3),(1, 1, 1),(1, 1, 2),(2, 1, 2),(1, 2, 1),(2, 2, 1),(1, 4, 1),(2, 5, 2),(1, 8, 1),(2, 9, 2),(1, 16, 1),(2, 17, 2)]
    [10992, 10784, 8, 128, 64, 512, 256, 2048, 1024, 8192, 4096, 5, 10788, 6]
    ![.inl (none,0),.inl (some 0,0),.inl (some 0,1),.inl (some 1,0),.inl (some 1,1),.inl (some 2,0),.inl (some 2,1),.inl (some 3,0),.inl (some 3,1),.inl (some 4,0),.inl (some 4,1),.inr (0,0),.inr (0,1),.inr (1,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


theorem orbBound10 : Module.finrank F (allowed F10.frame.1) ≤ 2 := by
  exact certificate (n := 14) F10.frame.1 (fun x => Sparse.ev F10.rows x x)
    (fun x => F10.cr x x)
    ![(0, 0, 1),(0, 0, 2),(0, 0, 3),(1, 1, 1),(1, 1, 2),(1, 2, 1),(1, 2, 2),(2, 3, 2),(1, 4, 1),(2, 4, 1),(1, 8, 1),(1, 8, 2),(1, 16, 1),(1, 16, 2)]
    [848, 40, 16, 8, 64, 512, 2048, 1024, 8192, 4096, 5, 132, 4, 6]
    ![.inl (none,0),.inl (none,1),.inl (some 0,0),.inl (some 0,1),.inl (some 1,0),.inl (some 2,0),.inl (some 3,0),.inl (some 3,1),.inl (some 4,0),.inl (some 4,1),.inr (0,0),.inr (0,1),.inr (1,0),.inr (1,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


theorem orbBound11 : Module.finrank F (allowed F11.frame.1) ≤ 2 := by
  exact certificate (n := 14) F11.frame.1 (fun x => Sparse.ev F11.rows x x)
    (fun x => F11.cr x x)
    ![(0, 0, 1),(0, 0, 2),(0, 0, 3),(1, 1, 1),(1, 2, 1),(1, 2, 2),(2, 2, 2),(2, 3, 2),(1, 4, 1),(2, 4, 1),(1, 8, 1),(2, 10, 2),(1, 16, 1),(2, 18, 2)]
    [152, 11232, 136, 128, 176, 10432, 256, 1024, 2048, 4096, 8192, 5, 132, 6]
    ![.inl (none,0),.inl (none,1),.inl (some 0,0),.inl (some 0,1),.inl (some 1,0),.inl (some 1,1),.inl (some 2,0),.inl (some 3,0),.inl (some 3,1),.inl (some 4,0),.inl (some 4,1),.inr (0,0),.inr (0,1),.inr (1,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms orbBound11

end Gruppen2048.Binary.Fourth.Layer.Pilot5222
