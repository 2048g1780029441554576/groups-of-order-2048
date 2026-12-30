module

public import Gruppen2048.QuarticFlatJointComplete
public import Gruppen2048.QuarticFlatManyAxes

/-! Vector-valued readout of quadratic rows and its realization on a parent group. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold

variable {d e r k : ℕ} {a : Base d e} {p : Base.Many.Data a}

abbrev Rows (d k : ℕ) := Vec k →ₗ[F] Coeffs d
abbrev Marks (d k : ℕ) := Vec k →ₗ[F] Third.Target d

def read (Q : Rows d k) (v : Vec d) : Vec k := fun i => Scalar.value (Q (unit i)) v

def evalAt (v : Vec d) : Coeffs d →ₗ[F] F where
  toFun q := Scalar.value q v
  map_add' _ _ := Scalar.add _ _ _
  map_smul' _ _ := Scalar.scale _ _ _

noncomputable abbrev dualVec (k : ℕ) := (Code.coordinates k).symm

theorem dual_unit (i : Fin k) : dualVec k (unit i) = coordForm i := Incidence.coord_unit i

theorem dual_swap (v w : Vec k) : dualVec k v w = dualVec k w v := by
  change Pairing.covecOfVec v w = Pairing.covecOfVec w v
  simp only [Pairing.covecOfVec,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem read_value (Q : Rows d k) (v z) :
    Scalar.value (Q z) v = dualVec k z (read Q v) := by
  rw [dual_swap]
  have he : read Q v = Code.coordinates k ((evalAt v).comp Q) := rfl
  rw [he,dualVec,LinearEquiv.symm_apply_apply]
  rfl

theorem read_ext {P Q : Rows d k} (h : ∀ v, read P v = read Q v) : P = Q := by
  apply LinearMap.ext
  intro z
  exact Scalar.ext fun v => by rw [read_value,read_value,h]

noncomputable def rowsOf (a : Base d e) (U : Vec e →ₗ[F] Vec k) : Rows d k :=
  a.rowMap.comp (U.dualMap.comp (dualVec k).toLinearMap)

theorem read_of (a : Base d e) (U : Vec e →ₗ[F] Vec k) (v) :
    read (rowsOf a U) v = U (quad a.S v) := by
  funext i
  change Scalar.value (a.rowMap ((dualVec k (unit i)).comp U)) v = _
  rw [a.row_eval,dual_unit]
  rfl

theorem row_lift (a : Base d e) (Q : Rows d k) (h : LinearMap.range Q ≤ middleSpace a.S) :
    ∃ U : Vec e →ₗ[F] Vec k, ∀ v, U (quad a.S v) = read Q v := by
  rw [← a.row_space] at h
  choose l hl using fun i : Fin k => h (LinearMap.mem_range_self Q (unit i))
  refine ⟨LinearMap.pi l,fun v => funext fun i => ?_⟩
  change l i (quad a.S v) = Scalar.value (Q (unit i)) v
  rw [← hl,a.row_eval]

def markArray (M : Marks d k) : Rows d k →ₗ[F] ArrayQ d :=
  ∑ i, (fixedCol (M (unit i))).comp (LinearMap.applyₗ (R := F) (M₂ := Coeffs d) (unit i))

theorem mark_eval (M : Marks d k) (Q : Rows d k) (x) :
    expand (markArray M Q) x = M (read Q x) := by
  change expansion d (markArray M Q) x = _
  rw [markArray,LinearMap.sum_apply,map_sum,Finset.sum_apply]
  conv_rhs => rw [← tensor_sum_unit (read Q x),map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  exact fixedCol_value _ (Q (unit i)) x

end Gruppen2048.Binary.Fourth.Flat.Joint
