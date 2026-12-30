module
public import Gruppen2048.FlatWLimit
public import Gruppen2048.FlatWTreeAll
public import Gruppen2048.FlatWRingAll
public import Gruppen2048.FlatWPathAll

@[expose] public section
namespace Gruppen2048.Flat.V.Forest
open Binary Chain PC
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem checked : data.Verified := ⟨allTree,allRing,allPath⟩

theorem upper_431111 : profileCount [4,3,1,1,1,1] ≤ 52719 := checked.bound

theorem target_bound : Nat.card Target ≤ 36047 := by
  have he := Nat.card_le_card_of_surjective _ checked.onto
  rw [checked.size] at he
  exact he

theorem count_iff :
    profileCount [4,3,1,1,1,1] = 52719 ↔ Function.Injective (label ∘ data.param) :=
  checked.eq_iff

#print axioms checked
#print axioms upper_431111
#print axioms target_bound
#print axioms count_iff

end Gruppen2048.Flat.V.Forest
