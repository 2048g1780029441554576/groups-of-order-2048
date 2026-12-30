module

public import Gruppen2048.QuarticFlatIncUpper

/-! Low rows in a prescribed subspace and the divisibility from translation by the plane. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Incidence

open Third Third.Pairing

variable {d : ℕ} {P : BasisChange d} (c : Character P) (J : Plane (drift P))
    {U : Submodule F (Coeffs d)}

abbrev fit (C : Covec d) (J : Plane (drift P)) (U : Submodule F (Coeffs d)) :=
  U ⊓ (floorSpace C J).comap (shift P)

abbrev Usable (C : Covec d) (J : Plane (drift P)) (U : Submodule F (Coeffs d)) :=
  Outside (floorSpace C J) (fit C J U)

noncomputable def cut (P : BasisChange d) (C : Covec d) (U : Submodule F (Coeffs d)) :=
  tally fun J : Plane (drift P) => degree J * Nat.card (Usable C J U)

theorem floor_fit (h : products c.val ≤ U) : floorSpace c.val J ≤ fit c.val J U :=
  fun _ hx => ⟨h (floor_le _ _ hx),shift_floor c.property.2 hx⟩

theorem fit_size (U : Submodule F (Coeffs d)) :
    Nat.card (fit c.val J U) = nulls ((shift P).comp U.subtype) *
      meetSize ((U.map (shift P)).comap (pureLinear c.val)) J.val := by
  let T := (shift P).comp U.subtype
  let e : fit c.val J U ≃ {v : U // T v ∈ floorSpace c.val J} :=
    ⟨fun x => ⟨⟨_,x.property.1⟩,x.property.2⟩,fun x => ⟨_,x.val.property,x.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr e,preimage_rank,← nulls_eq,mul_comm]
  have hr : LinearMap.range T = U.map (shift P) := by
    rw [show T = (shift P).comp U.subtype from rfl,LinearMap.range_comp,Submodule.range_subtype]
  rw [hr]
  exact congrArg (_ * ·) (meet_map (prod_inj c.property.1) J.val _)

theorem fit_prod : Nat.card (fit c.val J (products c.val)) =
    nulls (drift P) * meetSize (LinearMap.range (drift P)) J.val := by
  let f : {v : Covec d // drift P v ∈ J.val} → fit c.val J (products c.val) :=
    fun v => ⟨pureLinear c.val v.val,⟨_,rfl⟩,⟨_,v.property,(shift_product c.property.2 _).symm⟩⟩
  have hb : Function.Bijective f := by
    refine ⟨fun _ _ h => Subtype.ext (prod_inj c.property.1 (congrArg Subtype.val h)),?_⟩
    rintro ⟨_,⟨v,rfl⟩,w,hw,he⟩
    have hh : w = drift P v := prod_inj c.property.1 (he.trans (shift_product c.property.2 v))
    exact ⟨⟨v,hh ▸ hw⟩,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hb),preimage_rank,← nulls_eq,meetSize,inf_comm,mul_comm]

theorem cut_dvd (h : products c.val ≤ U) : 4 ∣ cut P c.val U := by
  let := Fintype.ofFinite (Plane (drift P))
  unfold cut tally
  apply Finset.dvd_sum
  intro K _
  have hh := outside_dvd (floor_fit c K h)
  rw [floor_card c.property.1] at hh
  exact dvd_mul_of_dvd_right hh _

theorem cut_add (h : products c.val ≤ U) :
    cut P c.val U + weight P * 4 =
      tally fun K : Plane (drift P) => degree K * Nat.card (fit c.val K U) := by
  unfold cut weight
  rw [← tally_mul,← tally_add]
  apply tally_congr
  intro K
  rw [← mul_add,← outside_card (floor_fit c K h),floor_card c.property.1]

end Gruppen2048.Binary.Fourth.Flat.Incidence
