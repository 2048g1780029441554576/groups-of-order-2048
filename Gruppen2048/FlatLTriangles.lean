module
public import Gruppen2048.FlatLPilot
public import Gruppen2048.FlatLDouble
public import Gruppen2048.FlatLTri0_2
public import Gruppen2048.FlatLTri0_4
public import Gruppen2048.FlatLTri0_6
public import Gruppen2048.FlatLTri1_0
public import Gruppen2048.FlatLTri1_2
public import Gruppen2048.FlatLTri1_4
public import Gruppen2048.FlatLTri1_6
public import Gruppen2048.FlatLTri2_0
public import Gruppen2048.FlatLTri2_2
public import Gruppen2048.FlatLTri2_4
public import Gruppen2048.FlatLTri2_6
public import Gruppen2048.FlatLTri3_0
public import Gruppen2048.FlatLTri3_2
public import Gruppen2048.FlatLTri3_4
public import Gruppen2048.FlatLTri3_6
public import Gruppen2048.FlatLTri4_0
public import Gruppen2048.FlatLTri4_2
public import Gruppen2048.FlatLTri4_4
public import Gruppen2048.FlatLTri4_6
public import Gruppen2048.FlatLTri5_0
public import Gruppen2048.FlatLTri5_2
public import Gruppen2048.FlatLTri5_4
public import Gruppen2048.FlatLTri5_6
public import Gruppen2048.FlatLTri6_0
public import Gruppen2048.FlatLTri6_2
public import Gruppen2048.FlatLTri6_4
public import Gruppen2048.FlatLTri6_6
public import Gruppen2048.FlatLTri7_0
public import Gruppen2048.FlatLTri7_2
public import Gruppen2048.FlatLTri7_4
public import Gruppen2048.FlatLTri7_6
public import Gruppen2048.FlatLTri8_0
public import Gruppen2048.FlatLTri8_2
public import Gruppen2048.FlatLTri8_4
public import Gruppen2048.FlatLTri8_6
public import Gruppen2048.FlatLTri9_0
public import Gruppen2048.FlatLTri9_2
public import Gruppen2048.FlatLTri9_4
public import Gruppen2048.FlatLTri9_6
public import Gruppen2048.FlatLTri10_0
public import Gruppen2048.FlatLTri10_2
public import Gruppen2048.FlatLTri10_4
public import Gruppen2048.FlatLTri10_6
public import Gruppen2048.FlatLTri11_0
public import Gruppen2048.FlatLTri11_2
public import Gruppen2048.FlatLTri11_4
public import Gruppen2048.FlatLTri11_6
public import Gruppen2048.FlatLTri12_0
public import Gruppen2048.FlatLTri12_2
public import Gruppen2048.FlatLTri12_4
public import Gruppen2048.FlatLTri12_6
public import Gruppen2048.FlatLTri13_0
public import Gruppen2048.FlatLTri13_2
public import Gruppen2048.FlatLTri13_4
public import Gruppen2048.FlatLTri13_6
public import Gruppen2048.FlatLTri14_0
public import Gruppen2048.FlatLTri14_2
public import Gruppen2048.FlatLTri14_4
public import Gruppen2048.FlatLTri14_6
public import Gruppen2048.FlatLTri15_0
public import Gruppen2048.FlatLTri15_2
public import Gruppen2048.FlatLTri15_4
public import Gruppen2048.FlatLTri15_6

@[expose] public section
namespace Gruppen2048.Flat.L

set_option maxHeartbeats 80000000
set_option Elab.async false
set_option maxRecDepth 8192

theorem tri_all (i : I) (j : Fin 8) : Triangle i j := by
  fin_cases i <;> fin_cases j
  · exact tri0_0
  · exact tri0_1
  · exact tri0_2
  · exact tri0_3
  · exact tri0_4
  · exact tri0_5
  · exact tri0_6
  · exact tri0_7
  · exact tri1_0
  · exact tri1_1
  · exact tri1_2
  · exact tri1_3
  · exact tri1_4
  · exact tri1_5
  · exact tri1_6
  · exact tri1_7
  · exact tri2_0
  · exact tri2_1
  · exact tri2_2
  · exact tri2_3
  · exact tri2_4
  · exact tri2_5
  · exact tri2_6
  · exact tri2_7
  · exact tri3_0
  · exact tri3_1
  · exact tri3_2
  · exact tri3_3
  · exact tri3_4
  · exact tri3_5
  · exact tri3_6
  · exact tri3_7
  · exact tri4_0
  · exact tri4_1
  · exact tri4_2
  · exact tri4_3
  · exact tri4_4
  · exact tri4_5
  · exact tri4_6
  · exact tri4_7
  · exact tri5_0
  · exact tri5_1
  · exact tri5_2
  · exact tri5_3
  · exact tri5_4
  · exact tri5_5
  · exact tri5_6
  · exact tri5_7
  · exact tri6_0
  · exact tri6_1
  · exact tri6_2
  · exact tri6_3
  · exact tri6_4
  · exact tri6_5
  · exact tri6_6
  · exact tri6_7
  · exact tri7_0
  · exact tri7_1
  · exact tri7_2
  · exact tri7_3
  · exact tri7_4
  · exact tri7_5
  · exact tri7_6
  · exact tri7_7
  · exact tri8_0
  · exact tri8_1
  · exact tri8_2
  · exact tri8_3
  · exact tri8_4
  · exact tri8_5
  · exact tri8_6
  · exact tri8_7
  · exact tri9_0
  · exact tri9_1
  · exact tri9_2
  · exact tri9_3
  · exact tri9_4
  · exact tri9_5
  · exact tri9_6
  · exact tri9_7
  · exact tri10_0
  · exact tri10_1
  · exact tri10_2
  · exact tri10_3
  · exact tri10_4
  · exact tri10_5
  · exact tri10_6
  · exact tri10_7
  · exact tri11_0
  · exact tri11_1
  · exact tri11_2
  · exact tri11_3
  · exact tri11_4
  · exact tri11_5
  · exact tri11_6
  · exact tri11_7
  · exact tri12_0
  · exact tri12_1
  · exact tri12_2
  · exact tri12_3
  · exact tri12_4
  · exact tri12_5
  · exact tri12_6
  · exact tri12_7
  · exact tri13_0
  · exact tri13_1
  · exact tri13_2
  · exact tri13_3
  · exact tri13_4
  · exact tri13_5
  · exact tri13_6
  · exact tri13_7
  · exact tri14_0
  · exact tri14_1
  · exact tri14_2
  · exact tri14_3
  · exact tri14_4
  · exact tri14_5
  · exact tri14_6
  · exact tri14_7
  · exact tri15_0
  · exact tri15_1
  · exact tri15_2
  · exact tri15_3
  · exact tri15_4
  · exact tri15_5
  · exact tri15_6
  · exact tri15_7

theorem tri (i : I) (a b : K i) (k) : (a*b)*gen k = a*(b*gen k) := by
  let j : Fin 8 := ⟨a.x.val/16,by omega⟩
  let t : Fin 16 := ⟨a.x.val%16,by omega⟩
  have he : (elt (16*j.val+t.val) : K i) = a := by
    unfold elt j t
    cases a
    congr 2
    dsimp
    omega
  have hh := tri_all i j t b k
  dsimp only at hh
  rwa [he] at hh

end Gruppen2048.Flat.L
