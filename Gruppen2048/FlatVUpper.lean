module
public import Gruppen2048.FlatVQuot
public import Gruppen2048.FlatVCardMap

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

theorem size_of (h : ExactAtlas) (ht : Nat.card Catalogue = 23216) :
    Nat.card Param = 1485824 := by
  rw [Param,Nat.card_prod,h.card,ht,Form,Nat.card_fin]

theorem bound_of (h : Nat.card Param = 1485824) :
    profileCount [4,3,1,1,1,1] ≤ 1502496 := by
  letI : Finite Param := Nat.finite_of_card_ne_zero (by rw [h];decide +kernel)
  have he := Nat.card_le_card_of_surjective label label_onto
  rw [sum_431111,Chain.fall43]
  exact Nat.add_le_add_left (he.trans h.le) _

#print axioms bound_of
end Gruppen2048.Flat.V
