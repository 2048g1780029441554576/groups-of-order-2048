module

public import Gruppen2048.QuarticFlatJointMatrix

/-! Certificates that lists of bit columns generate the range of a linear map. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Third.Pairing Incidence

variable {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {m n k : ℕ} {xs ys : List ℕ}

def Generates (Z : V →ₗ[F] Vec n) (xs : List ℕ) :=
  Submodule.span F (Pairing.values n xs) = LinearMap.range Z

theorem Generates.prod (Z : V × W →ₗ[F] Vec n)
    (h : Generates (Z.comp (LinearMap.inl F V W)) xs)
    (g : Generates (Z.comp (LinearMap.inr F V W)) ys) : Generates Z (xs++ys) := by
  unfold Generates at *
  rw [values_append,Submodule.span_union,h,g]
  rw [← LinearMap.range_coprod]
  congr 1
  apply LinearMap.ext
  rintro ⟨x,y⟩
  change Z (x,0) + Z (0,y) = _
  rw [← map_add]
  simp

theorem Generates.parts (Z : V →ₗ[F] Vec n) (ι : Fin k → W →ₗ[F] V)
    (split : ∀ v, ∃ f : Fin k → W, ∑ i, ι i (f i) = v)
    (fs : ℕ → List ℕ) (h : ∀ i : Fin k, Generates (Z.comp (ι i)) (fs i.val)) :
    Generates Z ((List.range k).flatMap fs) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨i,hi,hy⟩ := List.mem_flatMap.mp hy
    have hh : unpack n y ∈ Submodule.span F (Pairing.values n (fs i)) := Submodule.subset_span ⟨_,hy,rfl⟩
    rw [show Submodule.span F (Pairing.values n (fs i)) = _ from h ⟨i,List.mem_range.mp hi⟩] at hh
    obtain ⟨x,hx⟩ := hh
    exact ⟨_,hx⟩
  rintro _ ⟨v,rfl⟩
  obtain ⟨f,hf⟩ := split v
  rw [← hf,map_sum]
  apply Submodule.sum_mem
  intro i _
  have hh : Z (ι i (f i)) ∈ Submodule.span F (Pairing.values n (fs i.val)) := by
    rw [h i]
    exact LinearMap.mem_range_self _ _
  refine Submodule.span_mono ?_ hh
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨_,List.mem_flatMap.mpr ⟨_,List.mem_range.mpr i.isLt,hy⟩,rfl⟩

theorem Generates.units (A : V ≃ₗ[F] Vec m) (Z : V →ₗ[F] Vec n) (f : ℕ → ℕ)
    (h : ∀ i : Fin m, unpack n (f i.val) = Z (A.symm (unit i))) :
    Generates Z ((List.range m).map f) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_,hx,rfl⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact ⟨_,(h ⟨_,List.mem_range.mp hi⟩).symm⟩
  rintro _ ⟨v,rfl⟩
  rw [← sum_coord_unit A v,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_,List.mem_map.mpr ⟨_,List.mem_range.mpr i.isLt,rfl⟩,h i⟩)

theorem Generates.sub {Y : Submodule F V} {A : V ≃ₗ[F] Vec m} (hs : Span A Y xs)
    (Z : Y →ₗ[F] Vec n) (f : ℕ → ℕ)
    (h : ∀ x ∈ xs, ∃ y : Y, A y.val = unpack m x ∧ unpack n (f x) = Z y) :
    Generates Z (xs.map f) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_,hx,rfl⟩
    obtain ⟨x,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨y,_,he⟩ := h x hi
    exact ⟨y,he.symm⟩
  let T := (Submodule.span F (Pairing.values n (xs.map f))).comap Z
  have he : Y ≤ T.map Y.subtype := by
    apply le_trans hs.eq.ge
    apply Submodule.span_le.mpr
    rintro v ⟨x,hx,hv⟩
    obtain ⟨y,hy,hz⟩ := h x hx
    exact ⟨y,Submodule.subset_span ⟨_,List.mem_map.mpr ⟨_,hx,rfl⟩,hz⟩,A.injective (hy.trans hv.symm)⟩
  rintro _ ⟨y,rfl⟩
  obtain ⟨z,hz,hzy⟩ := he y.property
  exact show y ∈ T from (Y.subtype_injective hzy) ▸ hz

end Gruppen2048.Binary.Fourth.Flat.Joint
