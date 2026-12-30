module

public import Gruppen2048.QuarticFlatIncCut

/-! Contribution of a nonzero mark on the distinguished hyperplane. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Incidence

open Third Third.Pairing

variable {d : ℕ} {P : BasisChange d} (c : Character P) (n : Mark P c.val) (J : Plane (drift P))

theorem rows_card {U : Submodule F (Coeffs d)}
    (h : ∀ q : Coeffs d, (Blank c.val n.val ∨ q ∈ products c.val) ↔ q ∈ U) :
    Nat.card (Rows c.val n.val J) = Nat.card (Usable c.val J U) := by
  let e : Rows c.val n.val J ≃ Usable c.val J U :=
    ⟨fun q => ⟨_,⟨(h _).mp q.property.2.2,q.property.1⟩,q.property.2.1⟩,
      fun q => ⟨_,q.property.1.2,q.property.2,(h _).mpr q.property.1.1⟩,
      fun _ => rfl,fun _ => rfl⟩
  exact Nat.card_congr e

theorem lower_weight (h : ¬Blank c.val n.val) (a : Lower c.val n.val J) :
    (lowerPacket c n J a).val.weight P = room (space P c.val ⊔ products n.val) := by
  let u := (lowerPacket c n J a).val
  rw [Packet.rank_weight,(u.low rfl (nonblank h)).2,Packet.doubleSpace,sup_comm,← sup_assoc]
  rfl

theorem lower_sum (h : ¬Blank c.val n.val) :
    lowerSum c n J = degree J * Nat.card (Usable c.val J (products c.val)) *
      room (space P c.val ⊔ products n.val) := by
  unfold lowerSum
  rw [tally_congr (lower_weight c n J h),tally_const,Nat.card_prod,fixed_floor c J,
    rows_card c n J (U := products c.val) (fun _ => or_iff_right h)]

theorem lower_total (h : ¬Blank c.val n.val) :
    tally (lowerSum c n) = middle P c.val n.val * 4 := by
  rw [tally_congr (lower_sum c n · h),tally_mul]
  change cut P c.val (products c.val) * _ = _
  rw [cut_mid c,middle,mul_right_comm]

theorem free_weight (h : Blank c.val n.val) (a : Lower c.val n.val J) :
    (lowerPacket c n J a).val.weight P = room (space P c.val ⊔ Submodule.span F {a.2.val}) := by
  let u := (lowerPacket c n J a).val
  rw [Packet.rank_weight,(u.free rfl h),sup_comm,← sup_assoc]
  rfl

theorem rows_inner (h : Blank c.val n.val) (U : Submodule F (Coeffs d)) :
    Nat.card {q : Rows c.val n.val J // q.val ∈ U} = Nat.card (Usable c.val J U) := by
  let e : {q : Rows c.val n.val J // q.val ∈ U} ≃ Usable c.val J U :=
    ⟨fun q => ⟨_,⟨q.property,q.val.property.1⟩,q.val.property.2.1⟩,
      fun q => ⟨⟨_,q.property.1.2,q.property.2,Or.inl h⟩,q.property.1.1⟩,
      fun _ => rfl,fun _ => rfl⟩
  exact Nat.card_congr e

end Gruppen2048.Binary.Fourth.Flat.Incidence
