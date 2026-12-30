module

public import Gruppen2048.CubicWideClasses
public import Gruppen2048.CubicSmallMix
public import Mathlib.Order.WellFounded

/-! Echelon charts give disjoint, based families of scalar solution spaces. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small

open Module Wide

variable {h t d e : ℕ} {s : Family d e}

structure Echelon (h t : ℕ) where
  col : Fin t → Vec h
  pos : Fin h → Fin t
  sorted : StrictMono pos
  pivot : ∀ j, col (pos j) = unit j
  before : ∀ j a, a < pos j → col a j = 0

namespace Echelon

variable (R : Echelon h t)

def rows : Dual F (Vec h) →ₗ[F] Vec t :=
  LinearMap.pi fun a => Dual.eval F (Vec h) (R.col a)

theorem rows_apply (φ : Dual F (Vec h)) (a : Fin t) : R.rows φ a = φ (R.col a) := rfl

theorem rows_pivot (φ : Dual F (Vec h)) (j : Fin h) : R.rows φ (R.pos j) = φ (unit j) := by
  rw [rows_apply, R.pivot]

theorem dual_ext {φ ψ : Dual F (Vec h)} (hx : ∀ j, φ (unit j) = ψ (unit j)) :
    φ = ψ := by
  apply LinearMap.ext
  intro x
  rw [← Pairing.flattenAux_sum_units x, map_sum, map_sum]
  simp only [map_smul, hx]

theorem rows_injective : Function.Injective R.rows := by
  intro φ ψ he
  apply dual_ext
  intro j
  rw [← R.rows_pivot, ← R.rows_pivot, he]

def leading (U : Submodule F (Vec t)) : Set (Fin t) :=
  {a | ∃ v ∈ U, v a ≠ 0 ∧ ∀ b < a, v b = 0}

theorem positions : Set.range R.pos = leading (LinearMap.range R.rows) := by
  ext a
  constructor
  · rintro ⟨j, rfl⟩
    let φ := LinearMap.proj (R := F) (φ := fun _ : Fin h => F) j
    refine ⟨R.rows φ, LinearMap.mem_range_self _ _, ?_, fun b hb => R.before _ b hb⟩
    rw [R.rows_pivot]
    change unit j j ≠ 0
    simp [unit]
  · rintro ⟨v, ⟨φ, rfl⟩, hn, hz⟩
    by_contra h
    apply hn
    rw [rows_apply, ← Pairing.flattenAux_sum_units (R.col a), map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : R.pos j ≠ a := fun hj => h ⟨j, hj⟩
    rcases lt_or_gt_of_ne hj with hj | hj
    · rw [map_smul, ← R.rows_pivot, hz _ hj, smul_zero]
    · rw [R.before _ _ hj, zero_smul, map_zero]

theorem unique (S : Echelon h t) (he : LinearMap.range R.rows = LinearMap.range S.rows) :
    R = S := by
  have hp : R.pos = S.pos := by
    rw [← StrictMono.range_inj_of_wellFoundedLT R.sorted S.sorted, R.positions, S.positions, he]
  have hw (φ : Dual F (Vec h)) : R.rows φ = S.rows φ := by
    obtain ⟨ψ, hψ⟩ := show R.rows φ ∈ LinearMap.range S.rows from
      he ▸ LinearMap.mem_range_self _ _
    have hφ : φ = ψ := by
      apply dual_ext
      intro j
      rw [← R.rows_pivot, ← S.rows_pivot, hp, hψ]
    exact (hφ ▸ hψ.symm : R.rows φ = S.rows φ)
  have hc : R.col = S.col := by
    funext a j
    exact congrFun (hw (LinearMap.proj j)) a
  cases R
  cases S
  congr

noncomputable def based (C : Vec t ≃ₗ[F] solveSpace s) : SolvePairs s h :=
  (solvePairsEquiv s h).symm ⟨C.toLinearMap.comp R.rows, C.injective.comp R.rows_injective⟩

theorem based_range (C : Vec t ≃ₗ[F] solveSpace s) :
    solveRange (R.based C) = (LinearMap.range R.rows).map C.toLinearMap := by
  have hg : solveMap (R.based C).property.1 = C.toLinearMap.comp R.rows :=
    congrArg Subtype.val ((solvePairsEquiv s h).apply_symm_apply _)
  rw [solveRange, hg, LinearMap.range_comp]

noncomputable def plane (C : Vec t ≃ₗ[F] solveSpace s) : Planes s h :=
  ⟨solveRange (R.based C), solveRange_finrank _⟩

theorem planes_injective (C : Vec t ≃ₗ[F] solveSpace s) :
    Function.Injective (fun M : Echelon h t => M.plane C) := by
  intro A B he
  have hg : solveRange (A.based C) = solveRange (B.based C) := congrArg Subtype.val he
  rw [based_range, based_range] at hg
  exact A.unique B (Submodule.map_injective_of_injective C.injective hg)

end Echelon

#print axioms Echelon.planes_injective

end Gruppen2048.Binary.Third.Small
