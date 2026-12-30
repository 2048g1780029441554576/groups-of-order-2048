module

public import Gruppen2048.LayerRootRowSwitchActual
public import Gruppen2048.LayerRootRowSwitchAmounts
public import Gruppen2048.LayerRootRowSwitchMatch0
public import Gruppen2048.LayerRootRowSwitchMatch1
public import Gruppen2048.LayerRootRowSwitchMatch2
public import Gruppen2048.LayerRootRowSwitchMatch3
public import Gruppen2048.LayerRootRowSwitchMatch4
public import Gruppen2048.LayerRootRowSwitchMatch5
public import Gruppen2048.LayerRootRowSwitchMatch6
public import Gruppen2048.LayerRootRowSwitchMatch7
public import Gruppen2048.LayerRootRowSwitchMatch8
public import Gruppen2048.LayerRootRowSwitchMatch9
public import Gruppen2048.LayerRootRowSwitchMatch10
public import Gruppen2048.LayerRootRowSwitchMatch11
public import Gruppen2048.LayerRootRowSwitchMatch12
public import Gruppen2048.LayerRootRowSwitchMatch13
public import Gruppen2048.LayerRootRowSwitchMatch14

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space

set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

structure Required : Prop where
  part0 : E0.needed
  part1 : E1.needed
  part2 : E2.needed
  part3 : E3.needed
  part4 : E4.needed
  part5 : E5.needed
  part6 : E6.needed
  part7 : E7.needed
  part8 : E8.needed
  part9 : E9.needed
  part10 : E10.needed
  part11 : E11.needed
  part12 : E12.needed
  part13 : E13.needed
  part14 : E14.needed

theorem addAmounts (n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 : ℕ)
    (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 : List Mark)
    (h0 : n0 = total m0)
    (h1 : n1 = total m1)
    (h2 : n2 = total m2)
    (h3 : n3 = total m3)
    (h4 : n4 = total m4)
    (h5 : n5 = total m5)
    (h6 : n6 = total m6)
    (h7 : n7 = total m7)
    (h8 : n8 = total m8)
    (h9 : n9 = total m9)
    (h10 : n10 = total m10)
    (h11 : n11 = total m11)
    (h12 : n12 = total m12)
    (h13 : n13 = total m13)
    (h14 : n14 = total m14) :
    [n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14].sum = ([m0,m1,m2,m3,m4,m5,m6,m7,m8,m9,m10,m11,m12,m13,m14].map total).sum := by
  simp only [List.map_cons,List.map_nil,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14]

theorem finish (h : Required) : profileCount [3,4,3,1] = 3405164 :=
  profile.trans (Eq.trans (addAmounts
    E0.fee E1.fee E2.fee E3.fee E4.fee E5.fee E6.fee E7.fee E8.fee E9.fee E10.fee E11.fee E12.fee E13.fee E14.fee
    Amount0.marks Amount1.marks Amount2.marks Amount3.marks Amount4.marks Amount5.marks Amount6.marks Amount7.marks Amount8.marks Amount9.marks Amount10.marks Amount11.marks Amount12.marks Amount13.marks Amount14.marks
    (E0.compare h.part0) (E1.compare h.part1) (E2.compare h.part2) (E3.compare h.part3) (E4.compare h.part4) (E5.compare h.part5) (E6.compare h.part6) (E7.compare h.part7) (E8.compare h.part8) (E9.compare h.part9) (E10.compare h.part10) (E11.compare h.part11) (E12.compare h.part12) (E13.compare h.part13) (E14.compare h.part14)) Amounts.amounts)

#print axioms finish

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space
