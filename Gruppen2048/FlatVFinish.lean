module
public import Gruppen2048.FlatVFiniteTest
public import Gruppen2048.FlatVClimb
public import Gruppen2048.FlatVPruned

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

variable {t : Plan} {r : Fin 36047 → Param}

namespace Plan.Paths

theorem upper (d : t.Paths r) (h : t.settles) : profileCount [4,3,1,1,1,1] ≤ 52719 := by
  have he := Nat.card_le_card_of_surjective _ (d.cover h)
  rw [Nat.card_fin] at he
  rw [sum_431111,Chain.fall43]
  exact Nat.add_le_add_left he _

theorem profile_iff (d : t.Paths r) (h : t.settles) :
    profileCount [4,3,1,1,1,1] = 52719 ↔ Apart r := by
  rw [reduce_431111 Chain.fall43,apart_iff]
  have hs := d.cover h
  constructor
  · intro he
    have hc : Nat.card (Fin 36047) = Nat.card Target := by rw [he,Nat.card_fin]
    exact ((Nat.bijective_iff_surjective_and_card _).mpr ⟨hs,hc⟩).1
  intro hi
  exact (Nat.card_congr (Equiv.ofBijective _ ⟨hi,hs⟩)).symm.trans (Nat.card_fin _)

theorem by_invariant (d : t.Paths r) (h : t.settles) {A : Type}
    (key : Param → A) (hr : Function.Injective (key ∘ r))
    (hb : ∀ u v, HoldB u v → key u = key v)
    (hz : ∀ u v, HoldZH u v → key u = key v) :
    profileCount [4,3,1,1,1,1] = 52719 := by
  rw [d.profile_iff h,apart_iff]
  exact fun a b he => hr (distinct_by hb hz (u:=r a) (v:=r b) he)

end Plan.Paths

#print axioms Plan.Paths.profile_iff
#print axioms Plan.Paths.by_invariant
#print axioms pruned
#print axioms profile_quotient
#print axioms finite_test
#print axioms Link.band
end Gruppen2048.Flat.V
