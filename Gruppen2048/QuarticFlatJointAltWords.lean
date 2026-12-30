module

public import Gruppen2048.QuarticFlatJointAlt

/-! Testing alternating matrices and nondegeneracy on packed columns. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Third.Pairing Incidence

variable {r : ℕ} {D : Bilinear r} {ds es : List ℕ}

noncomputable abbrev altCols (D : Bilinear r) (ds : List ℕ) :=
  Cols (LinearEquiv.refl F (Vec r)) (Code.coordinates r) D ds

def altCheck (r : ℕ) (ds : List ℕ) :=
  ds.length == r && (ds.all fun x => decide (x < 2^r)) &&
    (List.range r).all fun i => !ds[i]!.testBit i &&
      (List.range r).all fun j => ds[i]!.testBit j == ds[j]!.testBit i

theorem alt_diag (D : Bilinear r) (hs : ∀ i j, D (unit i) (unit j) = D (unit j) (unit i))
    (hz : ∀ i, D (unit i) (unit i) = 0) : ∀ x, D x x = 0 := by
  have he : D = D.flip := bil_ext hs
  have hc (x y) : D x y = D y x := LinearMap.congr_fun (LinearMap.congr_fun he x) y
  let L : Covec r := lineAdditive (fun x => D x x) (by
    intro x y
    simp only [map_add,LinearMap.add_apply,hc y x]
    have h := tensor_add_self (D x y)
    linear_combination h)
  intro x
  change L x = 0
  rw [← vec_units x,map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul,show L (unit i) = 0 from hz i,smul_zero]

theorem alt_exists (h : altCheck r ds = true) : ∃ D : Alt r, altCols D.val ds := by
  simp only [altCheck,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_iff] at h
  let D := (dualVec r).toLinearMap.comp (bitMap r ds)
  have he (i j : Fin r) : D (unit i) (unit j) = scalarBit (ds[i.val]!.testBit j.val) := by
    change dualVec r (bitMap r ds (unit i)) (unit j) = _
    rw [bitMap_unit,dual_swap,dual_unit]
    rfl
  refine ⟨⟨D,alt_diag D (fun i j => ?_) (fun i => ?_)⟩,h.1.1,h.1.2,fun i => ?_⟩
  · rw [he,he,(h.2 _ (List.mem_range.mpr i.isLt)).2 _ (List.mem_range.mpr j.isLt)]
  · have hh : ds[i.val]!.testBit i.val = false := by simpa using (h.2 _ (List.mem_range.mpr i.isLt)).1
    rw [he,hh]
    rfl
  change Code.coordinates r ((Code.coordinates r).symm (bitMap r ds (unit i))) = _
  rw [LinearEquiv.apply_symm_apply,bitMap_unit]

theorem alt_unique (h : altCols D ds) (g : altCols D es) : ds = es := by
  refine List.ext_getElem (h.len.trans g.len.symm) fun i hi hj => ?_
  have he := (h.unit_eq ⟨i,hi.trans_eq h.len⟩).symm.trans (g.unit_eq _)
  change unpack r ds[i]! = unpack r es[i]! at he
  rw [getElem!_pos ds i hi,getElem!_pos es i hj] at he
  exact unpack_inj (h.bound _ (List.getElem_mem hi)) (g.bound _ (List.getElem_mem hj)) he

theorem alt_inj (h : altCols D ds) : bitRank ds = r ↔ Function.Injective D := by
  let L := (Code.coordinates r).toLinearMap.comp D
  rw [bitRank_range (f := L) h.len h.bound h.unit_eq]
  have hi : Function.Injective L ↔ Function.Injective D :=
    ⟨fun h x y he => h (congrArg (Code.coordinates r) he),fun h => (Code.coordinates r).injective.comp h⟩
  rw [← hi,Finite.injective_iff_surjective,← LinearMap.range_eq_top]
  constructor
  · intro he
    apply Submodule.eq_top_of_finrank_eq
    rw [he,Module.finrank_pi,Fintype.card_fin]
  intro he
  rw [he,finrank_top,Module.finrank_pi,Fintype.card_fin]

end Gruppen2048.Binary.Fourth.Flat.Joint
