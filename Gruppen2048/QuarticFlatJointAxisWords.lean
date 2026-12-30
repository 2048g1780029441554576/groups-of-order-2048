module

public import Gruppen2048.QuarticFlatJointMotionPlane
public import Gruppen2048.QuarticFlatJointAltData

/-! Recovering the induced action from the linear factors in the frame witness. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Incidence

variable {d r k : ℕ} {g P : BasisChange d} {C C' : Covec d} {X X' : Floor d r}
    {K K' B : BasisChange k} {M M' : Marks d k} {Q Q' : Rows d k}

open Third.Pairing

variable {i : Fin d} {z : ℕ} {gs as : List ℕ}

variable {m : ℕ} {ps : Places} {f f' : Flags g r} {js js' : List ℕ}
    {J J' : Submodule F (Covec d)}

def induced (r : ℕ) (gs js hs : List ℕ) :=
  js.length == r && decide (GoodMatrix r hs) && (List.range r).all fun j =>
    applyBits gs js[j]! == applyBits js hs[j]!

theorem basis_action (hg : DualColumns g gs) {A : BasisChange r} {hs : List ℕ}
    (ha : Encodes A hs) (hl : js.length = r) (hb : ∀ x ∈ js, x < 2^d)
    (he : (List.range r).all (fun j => applyBits gs js[j]! == applyBits js hs[j]!) = true) :
    ∀ z, pullForm g (byWords (Code.coordinates d) r js z) =
      byWords (Code.coordinates d) r js (A z) := by
  let L := byWords (Code.coordinates d) r js
  have hc := byWords_cols (Code.coordinates d) hl hb
  have hu (j : Fin r) : pullForm g (L (unit j)) = L (A (unit j)) := by
    have hh : Code.coordinates d (L (unit j)) = unpack d js[j.val]! := hc.unit_eq j
    apply (Code.coordinates d).injective
    rw [← dual_act hg hh.symm,beq_iff_eq.mp (List.all_eq_true.mp he _ (List.mem_range.mpr j.isLt))]
    exact (hc.apply (v := A (unit j)) (ha.2.2 j)).symm
  intro z
  change Code.pulled g (L z) = L (A z)
  rw [← vec_units z,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,map_smul,map_smul]
  exact congrArg (z i • ·) (hu i)

theorem symp_words (hg : DualColumns g gs) (hj : Span (Code.coordinates d) (factorSpace f) js)
    {hs : List ℕ} (h : induced r gs js hs = true) {ls} (hl : AltList r ls) :
    symp f = sympCount r hs ls := by
  rw [induced,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_iff] at h
  have ha := encodes_dual (Code.dual_columns (decode_encodes h.1.2))
  have hu := basis_action hg ha h.1.1 hj.bound h.2
  rw [← symp_count ha hl]
  let L := byWords (Code.coordinates d) r js
  apply symp_basis f ((pureLinear f.val.1).comp L)
  · have hh : LinearMap.range L = factorSpace f :=
      (byWords_cols (Code.coordinates d) h.1.1 hj.bound).span.eq.symm.trans hj.eq
    rw [LinearMap.range_comp,hh,factors_image]
  intro z
  change advance g (pureLinear f.val.1 (L z)) = pureLinear f.val.1 (L _)
  rw [advance_product,pull_char f.property.2.1,hu]

set_option Elab.async false in
#print axioms symp_words

end Gruppen2048.Binary.Fourth.Flat.Joint
