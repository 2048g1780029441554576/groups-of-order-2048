module

public import Gruppen2048.QuarticFlatIncFlags

/-! The character, product and quadratic coefficient actions in the packed coordinates. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Incidence

open Third Third.Pairing

variable {d m : ℕ} {P : BasisChange d} {g : List ℕ} {ps : Places}
    {C n : Covec d}

open Code

abbrev drift (P : BasisChange d) := (pulled P).toLinearMap - LinearMap.id
abbrev shift (P : BasisChange d) := changeCoeffs P 1 - LinearMap.id
abbrev products (C : Covec d) := LinearMap.range (pureLinear C)
abbrev lines (C n : Covec d) := products C ⊔ LinearMap.range (lineLinear n)
abbrev space (P : BasisChange d) (C : Covec d) := LinearMap.range (shift P) ⊔ products C
abbrev stepWords (m : ℕ) (ps : Places) (g : List ℕ) := deltaWords m (coeffWords ps g)

theorem coord_unit (i : Fin d) : (coordinates d).symm (unit i) = coordForm i := by
  apply (coordinates d).injective
  rw [LinearEquiv.apply_symm_apply]
  funext j
  change (if i = j then (1 : F) else 0) = (if j = i then 1 else 0)
  simp [eq_comm]

theorem dual_cols (h : DualColumns P g) : Cols (coordinates d) (coordinates d) (pulled P).toLinearMap g := by
  refine ⟨h.1,h.2.1,fun i => ?_⟩
  rw [coord_unit,h.2.2]
  exact funext fun j => (covec_unpack (pullForm P (coordForm i)) j).symm

scoped instance finiteForms : Finite (Covec d) := Module.finite_of_finite F

theorem drift_correct (h : DualColumns P g) : Correct (coordinates d) (drift P) (flags d g) :=
  flags_correct (dual_cols h)

theorem product_cols (h : GoodPlaces d m ps) (C : Covec d) :
    Cols (coordinates d) (coeffCodec h) (pureLinear C) (columns d ps (covecCode C)) := by
  refine ⟨by simp [columns],?_,fun i => ?_⟩
  · intro y hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    exact productWord_bound h _ _
  rw [columns,map_bang _ (show i.val < (List.range d).length by simp),coord_unit]
  simp only [getElem!_pos (List.range d) i.val (by simp),List.getElem_range,
    ← covec_coord i,productWord_eq h,pureLinear_apply]

theorem line_span (h : GoodPlaces d m ps) (C n : Covec d) :
    Span (coeffCodec h) (lines C n) (columns d ps (covecCode C) ++ supportWords d ps (covecCode n)) :=
  (product_cols h C).span.append ⟨supportWords_bound h _,
    (supportWords_span h n).trans (lineLinear_range n)⟩

theorem shift_cols (h : GoodPlaces d m ps) (hg : DualColumns P g) :
    Cols (coeffCodec h) (coeffCodec h) (shift P) (stepWords m ps g) :=
  (of_rep (coeffWords_ok h hg)).delta

theorem identity_cols {V : Type} [AddCommGroup V] [Module F V] (A : V ≃ₗ[F] Vec d) :
    Cols A A LinearMap.id ((List.range d).map fun i => 2^i) := by
  refine ⟨by simp,?_,fun i => ?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact Nat.pow_lt_pow_right (by decide +kernel) (List.mem_range.mp hx)
  rw [map_bang _ (show i.val < (List.range d).length by simp),LinearMap.id_apply,
    LinearEquiv.apply_symm_apply,getElem!_pos (List.range d) i.val (by simp),List.getElem_range,
    deltaWords_unpack_pow]

end Gruppen2048.Binary.Fourth.Flat.Incidence
