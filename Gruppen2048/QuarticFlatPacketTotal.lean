module

public import Gruppen2048.QuarticFlatPacketRank

/-! Isolate the remaining incidence calculation from the classification and the certified word sum. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat

open Third Third.Pairing

def Incidence.Packet6 : Prop :=
  ∀ (P : BasisChange 6) g, g ∈ matrices6 → DualColumns P g →
    Packet.total P = Incidence.mass 6 21 places6 g * 8

theorem Incidence.packet_iff : Incidence.Packet6 ↔ Incidence.Correct6 := by
  simp only [Incidence.Packet6,Incidence.Correct6,Packet.total_eq,Nat.mul_left_inj
    (show (8 : ℕ) ≠ 0 by decide +kernel)]

theorem target_of_packets (h : Incidence.Packet6) : Nat.card (Target 6 3) = 248484 :=
  target_of_incidence (Incidence.packet_iff.mp h)

theorem profile_of_packets (h : Incidence.Packet6)
    (cyclic : Nat.card (Chain.FallTypes 0 6 2) = 308402729) :
    profileCount [6,3,1,1] = 308651213 := profile_of_incidence (Incidence.packet_iff.mp h) cyclic

end Gruppen2048.Binary.Fourth.Flat

open Gruppen2048.Binary.Fourth

set_option Elab.async false

#print axioms Flat.Base.Pattern.plane_two
#print axioms Flat.Base.Pattern.rebuild
#print axioms Flat.Base.Pattern.key_flags
#print axioms Flat.Base.Pattern.fixed_flags
#print axioms Flat.Base.Pattern.decoration_lower
#print axioms Flat.Base.Pattern.decoration_row
#print axioms Flat.Packet.realize
#print axioms Flat.Packet.same
#print axioms Flat.Packet.eight
#print axioms Flat.Packet.points_eight
#print axioms Flat.Packet.total_eq
#print axioms Flat.Packet.high
#print axioms Flat.Packet.low
#print axioms Flat.Packet.free
#print axioms Flat.Packet.rank_weight
#print axioms Flat.Incidence.packet_iff
#print axioms Flat.target_of_packets
#print axioms Flat.profile_of_packets
