module

public import Gruppen2048.QuarticFlatEight

/-! Count fixed sheets by a weighted sum over packets, with the exact multiplicity of eight. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Packet

open Third Code

variable {d : ℕ}

instance finitePacket : Finite (Packet d) := by
  let := Module.finite_of_finite F (M := Covec d)
  let f := fun u : Packet d => (u.C,(u.J : Set (Covec d)),u.q,u.p,u.s,u.n)
  apply Finite.of_injective f
  intro u v h
  simp only [f,Prod.mk.injEq] at h
  exact u.ext h.1 (SetLike.coe_injective h.2.1) h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

abbrev Fixed (g : BasisChange d) := {u : Packet d // u.Stable g}

noncomputable def place {g : BasisChange d} (u : Fixed g) : Occupied g :=
  ⟨u.val.key,(u.val.hit g).mp u.property⟩

theorem over_sheet (x : Sheets d 3) : Nat.card {u : Packet d // u.key = stratum x} = 8 := by
  obtain ⟨y,rfl⟩ := Quotient.exists_rep x
  have he : y.shape3.packet.key = stratum (sheet y) :=
    (key_of y.shape3).trans (Base.Pattern.key_realizes y.shape3_realizes)
  change Nat.card {u : Packet d // u.key = stratum (sheet y)} = 8
  rw [← he]
  exact y.shape3.packet.eight

noncomputable def swap (g : BasisChange d) :
    (Σ x : FixedSheets g, {u : Packet d // u.key = stratum x.val}) ≃
      (Σ u : Fixed g, {x : FixedSheets g // locate x = place u}) where
  toFun x := ⟨⟨x.2.val,(x.2.val.hit g).mpr ⟨x.1,x.2.property.symm⟩⟩,
    x.1,Subtype.ext x.2.property.symm⟩
  invFun u := ⟨u.2.val,u.1.val,congrArg Subtype.val u.2.property.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem points_eight (g : BasisChange d) [Fintype (Fixed g)] :
    Code.points 3 g * 8 = ∑ u : Fixed g, u.val.weight g := by
  classical
  let := Fintype.ofFinite (FixedSheets g)
  have he := Nat.card_congr (swap g)
  rw [Nat.card_sigma,Nat.card_sigma] at he
  simp only [over_sheet,Finset.sum_const,Finset.card_univ,smul_eq_mul] at he
  rw [Code.points,Nat.card_eq_fintype_card,he]
  exact Finset.sum_congr rfl fun u _ => (u.val.weight_eq g (place u) rfl).symm

noncomputable def total (g : BasisChange d) : ℕ :=
  let := Fintype.ofFinite (Fixed g)
  ∑ u : Fixed g, u.val.weight g

theorem total_eq (g : BasisChange d) : total g = Code.points 3 g * 8 := by
  let := Fintype.ofFinite (Fixed g)
  exact (points_eight g).symm

end Gruppen2048.Binary.Fourth.Flat.Packet
