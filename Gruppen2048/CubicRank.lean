module

public import Gruppen2048.CubicAffine

/-! Die Fixpunktzahlen der affinen Wirkung als Potenzen von zwei
oder null. Das konstante Glied darf bei der Lösbarkeitsprüfung
nicht weggelassen werden. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

open Layers Layers.Model

variable {d e h : ℕ}

namespace Datum

variable (A : Datum d e h) (g : A.stabilizer)

noncomputable def equation : A.space →ₗ[F] A.space :=
  LinearMap.id - A.linearPart g

theorem equation_apply (x : A.space) : A.equation g x = x - A.linearPart g x := rfl

theorem linear_fixed_card :
    Nat.card {x : A.space // A.linearPart g x = x} =
      2 ^ Module.finrank F (LinearMap.ker (A.equation g)) := by
  have he (x : A.space) : A.linearPart g x = x ↔ x ∈ LinearMap.ker (A.equation g) := by
    rw [LinearMap.mem_ker,A.equation_apply,sub_eq_zero,eq_comm]
  let i : {x : A.space // A.linearPart g x = x} ≃ LinearMap.ker (A.equation g) :=
    Equiv.subtypeEquivRight he
  rw [Nat.card_congr i,Module.natCard_eq_pow_finrank (K := F),Nat.card_zmod]

open scoped Classical in
noncomputable def term : ℕ :=
  if g • (0 : A.space) ∈ LinearMap.range (A.equation g) then
    2 ^ Module.finrank F (LinearMap.ker (A.equation g)) else 0

theorem fixed_pow : Nat.card (MulAction.fixedBy A.space g) = A.term g := by
  rw [A.fixed_card,A.linear_fixed_card,term]
  by_cases he : g • (0 : A.space) ∈ LinearMap.range (A.equation g)
  · have hh : ∃ x : A.space, x - A.linearPart g x = g • (0 : A.space) := he
    rw [ite_eq_left he,ite_eq_left hh]
  · have hh : ¬ ∃ x : A.space, x - A.linearPart g x = g • (0 : A.space) := he
    rw [ite_eq_right he,ite_eq_right hh]

noncomputable def linearMass : ℕ :=
  let := Fintype.ofFinite A.stabilizer
  ∑ g : A.stabilizer, A.term g

theorem mass_eq_linearMass : A.mass = A.linearMass := by
  unfold mass linearMass
  exact Finset.sum_congr rfl fun g _ => A.fixed_pow g

noncomputable def rankSum (d e h : ℕ) : ℕ :=
  let := Fintype.ofFinite (BaseTypes d e h)
  ∑ i : BaseTypes d e h, i.out.linearMass / Nat.card i.out.stabilizer

theorem profile_rank_sum (hs : d+e+h = 11) (hd : 0 < d) (he : 0 < e) (hh : 0 < h) :
    profileCount [d,e,h] = rankSum d e h := by
  rw [profile_orbit_sum hs hd he hh]
  unfold rankSum orbitSum
  exact Finset.sum_congr rfl fun i _ => by rw [mass_eq_linearMass]

end Datum

end Gruppen2048.Binary.Third
