module

public import Gruppen2048.LayerRootRowSwitchShelf0
public import Gruppen2048.LayerRootRowSwitchShelf1
public import Gruppen2048.LayerRootRowSwitchShelf2

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Catalogue

set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536

noncomputable def books : List Book := [book0,book1,book2,book3,book4,book5,book6,book7,book8,book9,book10,book11,book12,book13,book14]

theorem allParents : books.map Book.index = List.finRange 15 := by
  rfl

theorem frames : (books.map Book.n).sum = 41870 := by
  rfl

#print axioms allParents
#print axioms frames
end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Catalogue
