module

public import Gruppen2048.QuarticFlatJointMultiplicity

/-! Rank two and rank four account for every fixed sheet in middle dimensions four and five. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

variable {d e r k : ℕ} {a : Base d e} {p : Base.Many.Data a}
    {b : Bundle d r k} {U : Coordinates e r k}

open Incidence

noncomputable def mass (g : BasisChange d) (hr : 0 < r) (he : e = r + k) :=
  tally (fun b : Bundle d r k => size g (b.key hr he))

noncomputable def rankAt (s : Code.Strata d e) := (covers s).choose_spec.choose.rank

theorem over_stratum (s : Code.Strata d e) (hr : 0 < r) (he : e = r + k) :
    Nat.card {b : Bundle d r k // b.key hr he = s} =
      if rankAt s = r then multiplicity r k else 0 := by
  let p := (covers s).choose_spec.choose
  have hh : p.key = s := (covers s).choose_spec.choose_spec
  unfold rankAt
  have ht := over_card p hr he
  unfold OverKey at ht
  rw [hh] at ht
  exact ht

theorem multiplicity_pos (r k : ℕ) : 0 < multiplicity r k := by
  let : Finite (BasisChange k) := Finite.of_injective (fun B : BasisChange k => (B : Vec k → Vec k))
    (fun _ _ h => LinearEquiv.ext (congrFun h))
  have hh : 0 < Nat.card (BasisChange k) := Nat.card_pos
  unfold multiplicity
  positivity

theorem mass_div (g : BasisChange d) (hr : 0 < r) (he : e = r + k) :
    mass g hr he / multiplicity r k =
    tally (fun x : Fixed e g => if rankAt (Code.stratum x.val) = r then 1 else 0) := by
  rw [mass,count_family]
  suffices hh : tally (fun x : Fixed e g =>
      Nat.card {b : Bundle d r k // b.key hr he = Code.stratum x.val}) =
    tally (fun x : Fixed e g => if rankAt (Code.stratum x.val) = r then 1 else 0) *
      multiplicity r k by rw [hh,Nat.mul_div_cancel _ (multiplicity_pos r k)]
  rw [← tally_mul]
  apply tally_congr
  intro x
  rw [over_stratum]
  split <;> simp

theorem points (g : BasisChange d) {i j : ℕ} (h : e ≤ 5) (hi : e = 2+i) (hj : e = 4+j) :
    Code.points e g = mass g (by decide +kernel : 0 < 2) hi / multiplicity 2 i +
      mass g (by decide +kernel : 0 < 4) hj / multiplicity 4 j := by
  rw [mass_div,mass_div,← tally_add,Code.points,← Nat.mul_one (Nat.card _),← tally_const]
  apply tally_congr
  intro x
  have hh : rankAt (Code.stratum x.val) = 2 ∨ rankAt (Code.stratum x.val) = 4 :=
    Data.rank_cases _ h
  rcases hh with hh|hh <;> simp [hh]

set_option Elab.async false in
#print axioms points

end Gruppen2048.Binary.Fourth.Flat.Joint
