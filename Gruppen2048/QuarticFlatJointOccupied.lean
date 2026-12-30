module

public import Gruppen2048.QuarticFlatJointFourier
public import Gruppen2048.QuarticFlatJointLift

/-! Weight of the occupied bundles and the two linear factors for each stable choice of rows and marks. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

variable {d e r k : ℕ} {a : Base d e} {p : Base.Many.Data a}
    {b : Bundle d r k} {U : Coordinates e r k}
    {g : BasisChange d} {H : BasisChange r} {K : BasisChange k}
    {S : Vec r →ₗ[F] Vec k}

open Incidence

abbrev Good (g : BasisChange d) (r k : ℕ) := {b : Bundle d r k // Stable g b}

theorem mass_good (g : BasisChange d) (hr : 0 < r) (he : e = r + k) :
    mass g hr he = tally (fun b : Good g r k => weight g b.val.C b.val.M b.val.Q) := by
  rw [mass,tally_split (Stable g)]
  have hh : tally (fun b : {b : Bundle d r k // ¬Stable g b} => size g (b.val.key hr he)) = 0 := by
    refine (tally_congr (g := fun _ => 0) (fun b => size_zero _ ?_)).trans ?_
    · exact fun h => b.property ((b.val.hit hr he).mp h)
    rw [tally_const,mul_zero]
  rw [hh,add_zero]
  apply tally_congr
  intro b
  obtain ⟨a,p,U,h⟩ := b.val.realize hr he
  obtain ⟨B,hB⟩ := hit_iff.mp (h.stable.mpr b.property)
  rw [h.key hr he,size_eq hB,h.weight]

theorem factors {C : Covec d} {X : Floor d r} {M : Marks d k} {Q : Rows d k}
    (ha : AxisMove g X H) (hr : RowMove g X Q S K) (hm : MarkMove g C M K) :
    Nat.card (Quadratics M H S) = Nat.card (Symplectic H) * Nat.card (LiftRows g X M Q) := by
  rw [forms_count,lift_count ha hr hm]

end Gruppen2048.Binary.Fourth.Flat.Joint
