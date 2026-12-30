module

public import Gruppen2048.CubicSmallInterShear

/-! Identify the filtered rank computation with the full sum for one
last-layer conjugacy representative. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Inter

open Pairing Wide Wide.Three Support
open scoped Classical

variable {n t h q m d e w : ℕ} {Y : First t} {P : First d} {Z : First h}
    {rs gs ys zs : List ℕ} {ps : Places} {s : Family d e} {D : Codes}
    {tab : ℕ → ℕ × ℕ} {bs : Fin q → ℕ} {xs : Fin (h*n) → ℕ}

theorem cols_fit (t h : ℕ) (bs : Fin q → ℕ) : Packed.Fits q h (cols t h bs) := by
  intro u hu
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hu
  refine ⟨List.length_ofFn,?_⟩
  intro y hy
  obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hy
  have hj : j.val < (digits h t (bs a)).length := by rw [digits_length];exact j.isLt
  rw [getElem!_pos (digits h t (bs a)) j.val (by exact hj)]
  exact digits_bound _ _ _ _ (List.getElem_mem hj)

theorem coeffs_fit (d e t : ℕ) (ps : Places) (D : Codes) (bs : Fin q → ℕ)
    (hu : ∀ i, xs i < 2^m) : Packed.Fits q m (columns (coeffs d e t h n ps D xs bs)) := by
  intro u hu'
  obtain ⟨i,k,rfl⟩ := (column_mem _).mp hu'
  refine ⟨List.length_ofFn,?_⟩
  intro y hy
  obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hy
  refine applyBits_lt ?_ _
  intro z hz
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
  exact hu j

def compute (w d e t h n m : ℕ) (ps : Places) (D : Codes) (xs : Fin (h*n) → ℕ)
    (bs : Fin q → ℕ) :=
  Packed.evaluate w q m h t (columns (coeffs d e t h n ps D xs bs)) (cols t h bs)

variable [Fintype (Onto t h)] (M : Setup s t D tab)

theorem compute_eq (hp : GoodPlaces d n ps) (hr : SolveRows hp s rs) (hg : M.Good P Y)
    (hd : DualColumns P gs) (hy : Encodes Y ys) (hz : Encodes Z zs)
    (hx : Projects m (constant e h n ps rs gs zs) xs) (hu : ∀ i, xs i < 2^m)
    (hk : Kernel t h ys zs bs)
    (hm : m ≤ w) (ht : h ≤ t) (hn : t < w) (hl : d*e < w)
    (hw : 2^q * 2^(d*e) < Packed.base w - 1) :
    compute w d e t h n m ps D xs bs = subtotal M.T P Y Z := by
  obtain ⟨B,hB⟩ := basis hy hz hk
  let cs := columns (coeffs d e t h n ps D xs bs)
  let test (x : ℕ) := boundedRank h ((cols t h bs).map fun c => applyBits c x) = h
  have he : cs.length = d*e := by
    simp [cs,columns,List.length_flatten,List.sum_ofFn]
  rw [compute,Packed.evaluate_eq cs (cols t h bs) hm ht (he.trans_lt hl)
    List.length_ofFn hn (coeffs_fit d e t ps D bs hu) (cols_fit _ _ _) (by rw [he];exact hw),
    subtotal]
  unfold piece
  rw [← Finset.sum_filter,← Finset.sum_filter]
  let S := (Finset.range (2^q)).filter fun i => test i
  have hs (x : ℕ) (hx : x ∈ S) : Function.Surjective (B (unpack q x)).val :=
    (onto_iff B hB x).mpr (Finset.mem_filter.mp hx).2
  let point (x : ℕ) (hx : x ∈ S) : Onto t h := ⟨_,hs x hx⟩
  refine Finset.sum_bij point ?_ ?_ ?_ ?_
  · intro x hx'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(gap_iff _).mp (B (unpack q x)).property⟩
  · intro x hx' y hy' he'
    have hxy : unpack q x = unpack q y :=
      B.injective (Subtype.ext (congrArg (fun p : Onto t h => p.val) he'))
    exact unpack_inj (Finset.mem_range.mp (Finset.mem_filter.mp hx').1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hy').1) hxy
  · intro p hmem
    let a : LinearMap.ker (gap Y Z) := ⟨p.val,(gap_iff _).mpr (Finset.mem_filter.mp hmem).2⟩
    obtain ⟨v,hv⟩ := B.surjective a
    obtain ⟨i,hi⟩ := (unpack_bijective q).surjective v
    change unpack q i.val = v at hi
    have hu' : B (unpack q i.val) = a := by rw [hi,hv]
    have hb' : Function.Surjective (B (unpack q i.val)).val := by rw [hu'];exact p.property
    exact ⟨i.val,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt,
      (onto_iff B hB i.val).mp hb'⟩,Subtype.ext (congrArg (fun p : LinearMap.ker (gap Y Z) => p.val) hu')⟩
  · intro x hx'
    exact (weight M B hB hp hr hg hd hz hx x (hs x hx')).symm

#print axioms compute_eq

end Gruppen2048.Binary.Third.Small.Inter
