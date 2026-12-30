module

public import Gruppen2048.QuarticFlatJointSieve
public import Gruppen2048.QuarticFlatJointInvariant
public import Gruppen2048.CubicPolarLift

/-! An alternating form is determined by its strictly upper triangular entries. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Third.Pairing Incidence

variable {r : ℕ}

abbrev Bilinear (r : ℕ) := Vec r →ₗ[F] Covec r
abbrev Alt (r : ℕ) := {D : Bilinear r // ∀ x, D x x = 0}
abbrev Edge (r : ℕ) := {p : Fin r × Fin r // p.1 < p.2}

scoped instance finiteBilinear : Finite (Bilinear r) := Module.finite_of_finite F

theorem alt_polar (D : Bilinear r) : (∀ x, D x x = 0) ↔ ∃ q, Base.Many.polar q = D := by
  constructor
  · intro h
    obtain ⟨q,hq⟩ := polar_lift (fun x y => fromField (D x y))
      (by intros; simp) (by intros; simp) (by intro x; simp [h])
    refine ⟨q,LinearMap.ext fun x => LinearMap.ext fun y => ?_⟩
    rw [Base.Many.polar_eq,Scalar.form,Scalar.form,← map_add,hq,toField_from]
  rintro ⟨q,rfl⟩
  exact Base.Many.polar_self q

theorem alt_comm (D : Alt r) (x y) : D.val x y = D.val y x := by
  obtain ⟨q,hq⟩ := (alt_polar _).mp D.property
  rw [← hq,Base.Many.polar_symm]

theorem bil_ext {D E : Bilinear r} (h : ∀ i j, D (unit i) (unit j) = E (unit i) (unit j)) :
    D = E := by
  apply LinearMap.ext
  intro x
  rw [← vec_units x,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul]
  apply congrArg (x i • ·)
  apply LinearMap.ext
  intro y
  rw [← vec_units y,map_sum,map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul,map_smul,h]

theorem alt_bound (r : ℕ) : Nat.card (Alt r) ≤ 2 ^ Fintype.card (Edge r) := by
  let f (D : Alt r) (p : Edge r) := D.val (unit p.val.1) (unit p.val.2)
  have hi : Function.Injective f := by
    intro D E he
    apply Subtype.ext
    apply bil_ext
    intro i j
    rcases lt_trichotomy i j with hij|hij|hij
    · exact congrFun he ⟨(i,j),hij⟩
    · rw [hij,D.property,E.property]
    rw [alt_comm D,alt_comm E]
    exact congrFun he ⟨(j,i),hij⟩
  refine (Nat.card_le_card_of_injective f hi).trans_eq ?_
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card]

theorem symp_tally (H : BasisChange r) :
    Nat.card (Symplectic H) =
      tally (fun D : Alt r => indicator (Function.Injective D.val ∧ Preserves H D.val) 1) := by
  rw [tally_indicator,tally_const,mul_one]
  exact Nat.card_congr
    { toFun := fun D => ⟨⟨D.val,(alt_polar _).mpr D.property.2.2⟩,D.property.1,D.property.2.1⟩
      invFun := fun D => ⟨D.val.val,D.property.1,D.property.2,(alt_polar _).mp D.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end Gruppen2048.Binary.Fourth.Flat.Joint
