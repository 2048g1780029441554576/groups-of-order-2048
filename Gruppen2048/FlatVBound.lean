module
public import Gruppen2048.FlatVUpper
public import Gruppen2048.FlatVPass
public import Gruppen2048.FlatVCard

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

theorem points : Nat.card Point = 23216 := (ExactAtlas.card accepted).trans total
theorem parameters : Nat.card Param = 1485824 := size_of accepted total
instance : Finite Param := Nat.finite_of_card_ne_zero (by rw [parameters];decide +kernel)
theorem upper : profileCount [4,3,1,1,1,1] ≤ 1502496 := bound_of parameters

#print axioms points
#print axioms parameters
#print axioms upper
end Gruppen2048.Flat.V
