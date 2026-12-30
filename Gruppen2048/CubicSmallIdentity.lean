module

public import Gruppen2048.CubicSmallQuotient

/-! The packed identity contribution of one parent. The input consists
of d*e scalar shear columns on a basis of the scalar solution space. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small

open Packed Wide Pairing

variable {d e h t m : ℕ} {s : Family d e}

def scalarShear (i : Fin d) (k : Fin e) : Scalars d e →ₗ[F] Coeffs d where
  toFun x := toField (x.1 (unit k)) • monomial i i +
    ∑ l, toField (x.2 (unit l) (unit k)) • monomial i l
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add, add_smul,
      Finset.sum_add_distrib]
    abel
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, map_smul,
      smul_add, Finset.smul_sum, smul_assoc, RingHom.id_apply]

theorem slice_shear (p : SolvePairs s h) (i : Fin d) (k : Fin e) (j : Fin h) :
    slice j (shear (ofPair p) i k) =
      scalarShear i k (solveMap p.property.1 (coordForm j)).val := by
  rw [shear, map_add, map_sum, slice_tensor]
  simp only [slice_tensor]
  rfl

variable (C : Vec t ≃ₗ[F] solveSpace s) (π : Coeffs d →ₗ[F] Vec m)
  (ys : Fin d → Fin e → Fin t → ℕ)

def Shears : Prop := ∀ i k a, ys i k a < 2^m ∧
  π (scalarShear i k (C (unit a)).val) = unpack m (ys i k a)

def columns := (List.ofFn fun i => List.ofFn fun k => List.ofFn (ys i k)).flatten

theorem column_mem {y : List ℕ} :
    y ∈ columns ys ↔ ∃ i k, List.ofFn (ys i k) = y := by
  simp [columns, List.mem_flatten]

theorem Shears.value (hys : Shears C π ys) (R : Echelon h t) (i : Fin d) (k : Fin e) :
    project π h (shear (ofPair (R.based C)) i k) =
      unpack (h*m) (mix (R.maskList m) (List.ofFn (ys i k))) := by
  have he : solveMap (R.based C).property.1 = C.toLinearMap.comp R.rows :=
    congrArg Subtype.val ((solvePairsEquiv s h).apply_symm_apply _)
  funext z
  obtain ⟨⟨j,p⟩,rfl⟩ := finProdFinEquiv.surjective z
  rw [project_apply, slice_shear, he, LinearMap.comp_apply, Echelon.maskList,
    mix_apply R.col _ (fun a => (hys i k a).1)]
  let L := (π.comp (scalarShear i k)).comp ((solveSpace s).subtype.comp C.toLinearMap)
  change L (R.rows (coordForm j)) p = _
  rw [← flattenAux_sum_units (R.rows (coordForm j)), map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, Pi.smul_apply]
  change R.col a j * π (scalarShear i k (C (unit a)).val) p = _
  rw [(hys i k a).2]

theorem Shears.score (hys : Shears C π ys) (hs : Function.Surjective π)
    (hπ : LinearMap.ker π = middleSpace s) (R : Echelon h t) :
    Wide.score (ofPair (R.based C)) 1 =
      linearValue (m*h) ((columns ys).map (mix (R.maskList m))) := by
  let A := ofPair (R.based C)
  have he : values (h*m) ((columns ys).map (mix (R.maskList m))) =
      Set.range fun p : Fin d × Fin e => project π h (shear A p.1 p.2) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
      obtain ⟨i,k,rfl⟩ := (column_mem ys).mp hu
      exact ⟨(i,k), hys.value _ _ _ _ _ _⟩
    · rintro ⟨⟨i,k⟩, rfl⟩
      exact ⟨_, List.mem_map.mpr ⟨_, (column_mem ys).mpr ⟨i,k,rfl⟩, rfl⟩,
        (hys.value _ _ _ _ _ _).symm⟩
  rw [score_identity A π hs hπ, movement_project A π hπ,
    linearValue, mul_comm m h, boundedRank_eq, he]

theorem identity_sum {n : ℕ} (hys : Shears C π ys) (hs : Function.Surjective π)
    (hπ : LinearMap.ker π = middleSpace s) (L : List (Shape h t))
    (hp : (L.map Shape.p).Nodup) (hh : h ≤ t)
    (hc : size (L.map Shape.chart) = frames t h / frames h h)
    (hr : m*h ≤ n) (hl : (columns ys).length ≤ n)
    (hb : size (L.map Shape.chart) * 2^(columns ys).length < base n - 1) :
    parentScore h (1 : parent s) =
      batch n (size (L.map Shape.chart)) (m*h) (charts n m t (L.map Shape.chart)) (columns ys) := by
  have hw : ∀ u ∈ columns ys, ∀ y ∈ u, y < 2^m := by
    intro u hu y hy
    obtain ⟨i,k,rfl⟩ := (column_mem ys).mp hu
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hy
    exact (hys i k a).1
  rw [Shape.score_eq C L hp hh hc, Shape.packed_sum L (columns ys) hr hl hw hb]
  exact congrArg List.sum (List.map_congr_left fun R _ => Shears.score C π ys hys hs hπ R)

#print axioms identity_sum

end Gruppen2048.Binary.Third.Small
