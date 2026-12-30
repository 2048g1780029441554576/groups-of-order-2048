module

public import Gruppen2048.QuarticFlatIncMeet
public import Gruppen2048.CubicFoldCat

/-! Rectangular bit columns and subspaces represented by lists of generators. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Incidence

open Third Third.Pairing

variable {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {d m : ℕ} {A : V ≃ₗ[F] Vec d} {B : W ≃ₗ[F] Vec m}
    {Z : V →ₗ[F] W} {D : V →ₗ[F] V} {T : W →ₗ[F] W}
    {Y : Submodule F W} {xs ys zs ds ts : List ℕ}

structure Cols (A : V ≃ₗ[F] Vec d) (B : W ≃ₗ[F] Vec m) (Z : V →ₗ[F] W) (zs : List ℕ) : Prop where
  len : zs.length = d
  bound : ∀ z ∈ zs, z < 2 ^ m
  unit_eq : ∀ p : Fin d, B (Z (A.symm (unit p))) = unpack m zs[p.val]!

structure Span (B : W ≃ₗ[F] Vec m) (Y : Submodule F W) (ys : List ℕ) : Prop where
  bound : ∀ y ∈ ys, y < 2 ^ m
  eq : Submodule.span F (vectors B ys) = Y

theorem of_rep (h : Represents A D ds) : Cols A A D ds := ⟨h.1,h.2.1,h.2.2⟩

theorem Cols.delta (h : Cols A A D ds) :
    Cols A A (D - LinearMap.id) (deltaWords d ds) := by
  have hr : Represents A D ds := ⟨h.len,h.bound,h.unit_eq⟩
  refine ⟨by simp [deltaWords],deltaWords_bound hr,fun i => ?_⟩
  rw [deltaWord_unit hr,deltaWords,map_bang _ (show i.val < (List.range d).length by simp)]
  simp

theorem Cols.apply (h : Cols A B Z zs) {v : V} {x : ℕ} (hx : A v = unpack d x) :
    B (Z v) = unpack m (applyBits zs x) := by
  rw [unpack_applyBits h.len,← hx,← sum_coord_unit A v,map_sum,map_sum]
  simp only [map_smul,h.unit_eq,sum_coord_unit]

theorem Cols.comp (h : Cols A B Z zs) (g : Cols A A D ds) :
    Cols A B (Z.comp D) (image zs ds) := by
  refine ⟨by rw [image,List.length_map,g.len],?_,fun i => ?_⟩
  · intro y hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    exact applyBits_lt h.bound _
  rw [image,map_bang _ (show i.val < ds.length by rw [g.len]; exact i.isLt)]
  exact h.apply (g.unit_eq i)

theorem Cols.span (h : Cols A B Z zs) : Span B (LinearMap.range Z) zs := by
  refine ⟨h.bound,le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rintro w ⟨z,hz,hw⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hz
    refine ⟨A.symm (unit ⟨i,h.len ▸ hi⟩),B.injective ?_⟩
    rw [h.unit_eq,hw]
    simp only [getElem!_pos zs i hi]
  rintro _ ⟨v,rfl⟩
  rw [← sum_coord_unit A v,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  apply Submodule.smul_mem
  have hi : i.val < zs.length := by rw [h.len]; exact i.isLt
  exact Submodule.subset_span ⟨_,by rw [getElem!_pos zs i.val hi]; exact List.getElem_mem hi,h.unit_eq i⟩

theorem Span.rank (h : Span B Y ys) : boundedRank m ys = Module.finrank F Y := by
  rw [vectors_rank B,h.eq]

theorem Span.append {X : Submodule F W} (h : Span B Y ys) (g : Span B X xs) :
    Span B (Y ⊔ X) (ys ++ xs) := by
  constructor
  · intro z hz
    exact (List.mem_append.mp hz).elim (h.bound z) (g.bound z)
  rw [vectors_append,Submodule.span_union,h.eq,g.eq]

theorem Span.mapped (h : Span B Y ys) (g : Cols B B T ts) :
    Span B (Y.map T) (image ts ys) := by
  constructor
  · intro z hz
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
    exact applyBits_lt g.bound _
  have he : vectors B (image ts ys) = T '' vectors B ys := by
    ext w
    constructor
    · rintro ⟨z,hz,hw⟩
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      have hh := B.apply_symm_apply (unpack m x)
      exact ⟨_,⟨x,hx,hh⟩,B.injective ((g.apply hh).trans hw.symm)⟩
    rintro ⟨v,⟨x,hx,hv⟩,rfl⟩
    exact ⟨_,List.mem_map.mpr ⟨x,hx,rfl⟩,g.apply hv⟩
  rw [he,← Submodule.map_span,h.eq]

end Gruppen2048.Binary.Fourth.Flat.Incidence
