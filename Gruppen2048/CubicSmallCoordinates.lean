module

public import Gruppen2048.CubicSmallLinear
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Coordinates of the scalar compatibility equations and the induced shears. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small

open Pairing Wide

variable {d e n m : ℕ} {ps : Places} {s : Family d e} {rs : List ℕ}

def slot (d e : ℕ) : Fin ((d+1)*e) ≃ Option (Fin d) × Fin e :=
  finProdFinEquiv.symm.trans ((finSuccEquiv d).prodCongr (Equiv.refl _))

noncomputable def decode (d e : ℕ) : Vec ((d+1)*e) →ₗ[F] Scalars d e :=
  liftCombine fun i => solveUnit ((slot d e i).1) ((slot d e i).2)

theorem decode_unit (i : Fin ((d+1)*e)) :
    decode d e (unit i) = solveUnit ((slot d e i).1) ((slot d e i).2) := by
  rw [decode, Interval.unit_single_id, liftCombine_single]

theorem decode_bijective (d e : ℕ) : Function.Bijective (decode d e) := by
  have hs : Function.Surjective (decode d e) := by
    rw [← LinearMap.range_eq_top]
    apply top_unique
    rw [← solveUnit_span (d := d) (e := e)]
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    obtain ⟨i,rfl⟩ := (slot d e).surjective z
    exact ⟨unit i, decode_unit i⟩
  have hd : Module.finrank F (Vec ((d+1)*e)) = Module.finrank F (Scalars d e) := by
    rw [Interval.finrank_vec_frames, Module.finrank_prod, Module.finrank_linearMap,
      Module.finrank_linearMap, Module.finrank_linearMap]
    simp [add_mul, add_comm]
  refine (Nat.bijective_iff_surjective_and_card _).mpr ⟨hs, ?_⟩
  conv_rhs => rw [Module.natCard_eq_pow_finrank (K := F)]
  rw [Module.natCard_eq_pow_finrank (K := F), hd]

noncomputable def scalarCodec (d e : ℕ) : Scalars d e ≃ₗ[F] Vec ((d+1)*e) :=
  (LinearEquiv.ofBijective _ (decode_bijective d e)).symm

theorem decode_eval (L : Scalars d e →ₗ[F] Vec n)
    (w : Option (Fin d) → Fin e → ℕ)
    (hw : ∀ c k, L (solveUnit c k) = unpack n (w c k)) (x : ℕ) :
    L ((scalarCodec d e).symm (unpack _ x)) =
      unpack n (applyBits (List.ofFn fun i => w (slot d e i).1 (slot d e i).2) x) := by
  change L (decode d e (unpack _ x)) = _
  rw [unpack_applyBits (n := (d+1)*e) List.length_ofFn]
  simp only [decode, liftCombine, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, hw]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [getElem!_pos _ _ (by simp), List.getElem_ofFn]

def compatibility (d e : ℕ) (ps : Places) (rs : List ℕ) :=
  List.ofFn fun i =>
    let z := slot d e i
    applyBits (ps.map fun p => pack (solveBit (z.1.map Fin.val) p) (solvePoints d)) rs[z.2.val]!

theorem solve_eval (hp : GoodPlaces d n ps) (hr : SolveRows hp s rs) (x : ℕ) :
    solveAll s ((scalarCodec d e).symm (unpack _ x)) =
      unpack (solvePoints d).length (applyBits (compatibility d e ps rs) x) :=
  decode_eval (solveAll s)
    (fun c k => applyBits (ps.map fun p =>
      pack (solveBit (c.map Fin.val) p) (solvePoints d)) rs[k.val]!)
    (fun c k => (solveWord_eq hp hr c k).symm) x

theorem scalarShear_unit (i : Fin d) (k : Fin e) (c : Option (Fin d)) (j : Fin e) :
    scalarShear i k (solveUnit c j) = if j = k then monomial i (c.getD i) else 0 := by
  cases c with
  | none => by_cases h : k = j <;> simp [scalarShear, solveUnit, toField, unit, h, eq_comm]
  | some l =>
    change (0 : F) • monomial i i + (∑ a : Fin d, (unit a l * unit k j) • monomial i a) = _
    rw [zero_smul, zero_add, Finset.sum_eq_single l]
    · by_cases h : k = j <;> simp [unit, h, eq_comm]
    · intro a _ ha
      simp [unit, ha]
    · simp

def shearCols (ps : Places) (xs : Fin n → ℕ) (i : Fin d) (k : Fin e) :=
  List.ofFn fun a =>
    let z := slot d e a
    if z.2 = k then applyBits (List.ofFn xs)
      (productWord ps (2^i.val) (2^(z.1.getD i).val)) else 0

theorem shear_eval (hp : GoodPlaces d n ps) (xs : Fin n → ℕ) (i : Fin d) (k : Fin e) (x : ℕ) :
    quotient hp xs m (scalarShear i k ((scalarCodec d e).symm (unpack _ x))) =
      unpack m (applyBits (shearCols ps xs i k) x) := by
  refine decode_eval ((quotient hp xs m).comp (scalarShear i k))
    (fun c j => if j = k then applyBits (List.ofFn xs)
      (productWord ps (2^i.val) (2^(c.getD i).val)) else 0) ?_ x
  intro c j
  rw [LinearMap.comp_apply, scalarShear_unit]
  split
  · apply quotient_apply
    rw [monomial, ← covec_coord i, ← covec_coord (c.getD i), productWord_eq hp]
  · rw [map_zero, unpack_zero]

#print axioms solve_eval
#print axioms shear_eval

end Gruppen2048.Binary.Third.Small
