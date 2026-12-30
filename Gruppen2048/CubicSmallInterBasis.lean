module

public import Gruppen2048.CubicSmallInterCodec

/-! A rank check and the dimension formula certify an entire space
of intertwiners from the images of a proposed basis. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Inter

open Pairing Wide Support

variable {V : Type} [AddCommGroup V] [Module F V] {n t h q : ℕ}
    {Y : First t} {Z : First h} {ys zs : List ℕ}

theorem rank_of (C : V ≃ₗ[F] Vec n) (p : Vec t →ₗ[F] V) (ws : Fin t → ℕ)
    (hu : ∀ i, C (p (unit i)) = unpack n (ws i)) :
    Module.finrank F (LinearMap.range p) = boundedRank n (List.ofFn ws) := by
  have he : p = combine C ws := by
    refine lift_hom_ext fun i => ?_
    rw [← Interval.unit_single_id,combine_unit,← hu,C.symm_apply_apply]
  rw [he,combine_rank]

def images (t h : ℕ) (ys zs : List ℕ) :=
  List.ofFn fun i : Fin (t*h) => gapWord t h ys zs (2^i.val)

theorem gap_rank (hy : Encodes Y ys) (hz : Encodes Z zs) :
    Module.finrank F (LinearMap.range (gap Y Z)) = boundedRank (t*h) (images t h ys zs) := by
  let C := matrix t h
  have he : LinearMap.range ((gap Y Z).comp C.symm.toLinearMap) =
      LinearMap.range (gap Y Z) := by
    rw [LinearMap.range_comp,LinearEquiv.range,Submodule.map_top]
  rw [← he,images]
  apply rank_of C
  intro i
  apply gap_eq hy hz
  rw [deltaWords_unpack_pow]
  exact C.apply_symm_apply _

def Kernel (t h : ℕ) (ys zs : List ℕ) (bs : Fin q → ℕ) : Prop :=
  boundedRank (t*h) (images t h ys zs) + q = t*h ∧
  boundedRank (t*h) (List.ofFn bs) = q ∧ ∀ i, gapWord t h ys zs (bs i) = 0

instance (t h : ℕ) (ys zs : List ℕ) (bs : Fin q → ℕ) :
    Decidable (Kernel t h ys zs bs) := by
  unfold Kernel
  infer_instance

theorem basis (hy : Encodes Y ys) (hz : Encodes Z zs) {bs : Fin q → ℕ}
    (hb : Kernel t h ys zs bs) :
    ∃ B : Vec q ≃ₗ[F] LinearMap.ker (gap Y Z), ∀ i,
      matrix t h (B (unit i)).val = unpack _ (bs i) := by
  have hd := (gap Y Z).finrank_range_add_finrank_ker
  rw [gap_rank hy hz,(matrix t h).finrank_eq,Interval.finrank_vec_frames] at hd
  have hm (i : Fin q) : (matrix t h).symm (unpack _ (bs i)) ∈ LinearMap.ker (gap Y Z) := by
    rw [LinearMap.mem_ker,← (matrix t h).injective.eq_iff,
      gap_eq hy hz ((matrix t h).apply_symm_apply _),hb.2.2,unpack_zero,map_zero]
  obtain ⟨B,hB⟩ := basis_in_subspace (matrix t h) (LinearMap.ker (gap Y Z)) bs
    (Nat.add_left_cancel (hd.trans hb.1.symm)) hb.2.1 hm
  exact ⟨B,fun i => by rw [hB,LinearEquiv.apply_symm_apply]⟩

def col (t h : ℕ) (bs : Fin q → ℕ) (j : Fin t) :=
  List.ofFn fun i => (digits h t (bs i))[j.val]!

def cols (t h : ℕ) (bs : Fin q → ℕ) := List.ofFn (col t h bs)

theorem col_eq (B : Vec q ≃ₗ[F] LinearMap.ker (gap Y Z)) {bs : Fin q → ℕ}
    (hb : ∀ i, matrix t h (B (unit i)).val = unpack _ (bs i)) (x : ℕ) (j : Fin t) :
    (B (unpack q x)).val (unit j) = unpack h (applyBits (col t h bs j) x) := by
  have he : (B (unpack q x)).val = ∑ i, unpack q x i • (B (unit i)).val := by
    rw [← vec_units (unpack q x),map_sum]
    simp only [map_smul,Submodule.coe_sum,Submodule.coe_smul_of_tower,vec_units]
  rw [he,LinearMap.sum_apply,col,unpack_applyBits (List.length_ofFn)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply,getElem!_pos _ _ (by simp),List.getElem_ofFn,decoded (hb i)]

theorem onto_iff (B : Vec q ≃ₗ[F] LinearMap.ker (gap Y Z)) {bs : Fin q → ℕ}
    (hb : ∀ i, matrix t h (B (unit i)).val = unpack _ (bs i)) (x : ℕ) :
    Function.Surjective (B (unpack q x)).val ↔
      boundedRank h ((cols t h bs).map fun c => applyBits c x) = h := by
  rw [cols,List.map_ofFn,Function.comp_def,← rank_of (LinearEquiv.refl F (Vec h)) _ _ (col_eq B hb x),
    ← LinearMap.range_eq_top]
  exact ⟨fun he => by rw [he,finrank_top,Interval.finrank_vec_frames],
    fun he => Submodule.eq_top_of_finrank_eq (he.trans (Interval.finrank_vec_frames h).symm)⟩

#print axioms basis
#print axioms onto_iff

end Gruppen2048.Binary.Third.Small.Inter
