module

public import Gruppen2048.LayerRootRowSwitchCatalogue
public import Gruppen2048.LayerRootRowSwitchLedger0
public import Gruppen2048.LayerRootRowSwitchLedger1
public import Gruppen2048.LayerRootRowSwitchLedger2
public import Gruppen2048.LayerRootRowSwitchLedger3
public import Gruppen2048.LayerRootRowSwitchLedger4
public import Gruppen2048.LayerRootRowSwitchLedger5
public import Gruppen2048.LayerRootRowSwitchLedger6
public import Gruppen2048.LayerRootRowSwitchLedger7
public import Gruppen2048.LayerRootRowSwitchLedger8
public import Gruppen2048.LayerRootRowSwitchLedger9
public import Gruppen2048.LayerRootRowSwitchLedger10
public import Gruppen2048.LayerRootRowSwitchLedger11
public import Gruppen2048.LayerRootRowSwitchLedger12
public import Gruppen2048.LayerRootRowSwitchLedger13
public import Gruppen2048.LayerRootRowSwitchLedger14

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space

set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

noncomputable def costs := [E0.fee,E1.fee,E2.fee,E3.fee,E4.fee,E5.fee,E6.fee,E7.fee,E8.fee,E9.fee,E10.fee,E11.fee,E12.fee,E13.fee,E14.fee]

theorem addBooks (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 : Book)
    (n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 : ℕ)
    (h0 : b0.charge = n0)
    (h1 : b1.charge = n1)
    (h2 : b2.charge = n2)
    (h3 : b3.charge = n3)
    (h4 : b4.charge = n4)
    (h5 : b5.charge = n5)
    (h6 : b6.charge = n6)
    (h7 : b7.charge = n7)
    (h8 : b8.charge = n8)
    (h9 : b9.charge = n9)
    (h10 : b10.charge = n10)
    (h11 : b11.charge = n11)
    (h12 : b12.charge = n12)
    (h13 : b13.charge = n13)
    (h14 : b14.charge = n14) :
    ([b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14].map Book.charge).sum =
      [n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14].sum := by
  simp only [List.map_cons,List.map_nil,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14]

theorem profile : profileCount [3,4,3,1] = costs.sum :=
  Catalogue.decomposition.trans (addBooks
    Catalogue.book0 Catalogue.book1 Catalogue.book2 Catalogue.book3 Catalogue.book4 Catalogue.book5 Catalogue.book6 Catalogue.book7 Catalogue.book8 Catalogue.book9 Catalogue.book10 Catalogue.book11 Catalogue.book12 Catalogue.book13 Catalogue.book14
    E0.fee E1.fee E2.fee E3.fee E4.fee E5.fee E6.fee E7.fee E8.fee E9.fee E10.fee E11.fee E12.fee E13.fee E14.fee
    E0.priced E1.priced E2.priced E3.priced E4.priced E5.priced E6.priced E7.priced E8.priced E9.priced E10.priced E11.priced E12.priced E13.priced E14.priced)

#print axioms profile

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space
