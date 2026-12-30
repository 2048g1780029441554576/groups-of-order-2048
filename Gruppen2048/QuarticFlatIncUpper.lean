module

public import Gruppen2048.QuarticFlatIncOutside

/-! Upper decorations have four row representatives for every fixed point outside the plane. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Incidence

open Third Third.Pairing

variable {d : ℕ} {P : BasisChange d} (c : Character P) (n : Mark P c.val) (J : Plane (drift P))

noncomputable def upperCount (C n : Covec d) (J : Plane (drift P)) :=
  Nat.card {p : Coeffs d // p ∈ lines C n ∧ shift P p = 0 ∧ p ∉ floorSpace C J}

theorem upper_card :
    upperCount c.val n.val J + degree J = nulls ((shift P).comp (lines c.val n.val).subtype) := by
  let L := floorSpace c.val J ⊓ LinearMap.ker (shift P)
  let B := lines c.val n.val ⊓ LinearMap.ker (shift P)
  have hl : L ≤ B := inf_le_inf (le_sup_of_le_left (floor_le _ _)) le_rfl
  let e : {p : Coeffs d // p ∈ lines c.val n.val ∧ shift P p = 0 ∧ p ∉ floorSpace c.val J} ≃
      Outside L B := {
    toFun p := ⟨_,⟨p.property.1,p.property.2.1⟩,fun h => p.property.2.2 h.1⟩
    invFun p := ⟨_,p.property.1.1,p.property.1.2,fun h => p.property.2 ⟨h,p.property.1.2⟩⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [upperCount,Nat.card_congr e,← fixed_floor c J,nulls_res]
  exact outside_card hl

theorem upper_weight (a : Upper c.val n.val J) :
    (upperPacket c n J a).val.weight P = room (LinearMap.range (shift P) ⊔ lines c.val n.val) := by
  let u := (upperPacket c n J a).val
  rw [Packet.rank_weight,(u.high rfl).2,sup_comm]
  rfl

theorem upper_sum : upperSum c n J = upperCount c.val n.val J * 4 *
    room (LinearMap.range (shift P) ⊔ lines c.val n.val) := by
  unfold upperSum
  rw [tally_congr (upper_weight c n J),tally_const,Nat.card_prod,floor_card c.property.1]
  rfl

theorem upper_total : tally (upperSum c n) = high P c.val n.val * 4 := by
  have hc := tally_congr (upper_card c n)
  rw [tally_add,tally_const,mul_comm (Nat.card _)] at hc
  change tally (upperCount c.val n.val (P := P)) + weight P = _ at hc
  rw [tally_congr (upper_sum c n),tally_mul,tally_mul,high,← hc,Nat.add_sub_cancel]
  ring

end Gruppen2048.Binary.Fourth.Flat.Incidence
