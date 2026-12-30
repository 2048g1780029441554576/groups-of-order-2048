module

public import Gruppen2048.LayerRootRowSwitchBooks

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Catalogue

set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

theorem sumBooks (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 : Book) :
    fees (Fin.append (Fin.append (Fin.append b0.frames b1.frames) (Fin.append b2.frames (Fin.append b3.frames b4.frames))) (Fin.append (Fin.append (Fin.append b5.frames b6.frames) (Fin.append b7.frames (Fin.append b8.frames b9.frames))) (Fin.append (Fin.append b10.frames b11.frames) (Fin.append b12.frames (Fin.append b13.frames b14.frames))))) = ([b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14].map Book.charge).sum := by
  simp only [fees_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Book.charge,Nat.add_zero,Nat.add_assoc]

theorem decomposition : profileCount [3,4,3,1] = (books.map Book.charge).sum :=
  orbMass.trans (sumBooks book0 book1 book2 book3 book4 book5 book6 book7 book8 book9 book10 book11 book12 book13 book14)

#print axioms decomposition

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Catalogue
