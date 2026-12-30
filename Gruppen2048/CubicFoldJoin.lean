module

public import Gruppen2048.CubicFoldBatch

/-! Rangformel für die gemeinsame Abbildung `A.prod C`.
Der Rang von `d ↦ (A d, C d)` zerfällt in den Rang von `C` und die Dimension
des Bildes von `ker C` unter `A`. Der Beweis projiziert das Bild von `A.prod C`
auf die zweite Komponente und bestimmt Bild und Kern dieser Projektion. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

section Join

variable {D W E : Type} [AddCommGroup D] [Module F D] [AddCommGroup W] [Module F W]
    [AddCommGroup E] [Module F E]

/-- Projektion des Bildes von `A.prod C` auf die zweite Komponente. -/
noncomputable def joinProj (A : D →ₗ[F] W) (C : D →ₗ[F] E) :
    LinearMap.range (A.prod C) →ₗ[F] E :=
  (LinearMap.snd F W E).comp (LinearMap.range (A.prod C)).subtype

/-- Das Bild der Projektion ist genau das Bild von `C`. -/
theorem joinProj_range (A : D →ₗ[F] W) (C : D →ₗ[F] E) :
    LinearMap.range (joinProj A C) = LinearMap.range C := by
  refine Submodule.ext fun e => ⟨fun he => ?_, fun he => ?_⟩
  · obtain ⟨p, hp⟩ := LinearMap.mem_range.mp he
    obtain ⟨d, hd⟩ := LinearMap.mem_range.mp p.2
    have hs := congrArg (fun q : W × E => q.2) hd
    have h1 : C d = p.1.2 := hs
    have h2 : p.1.2 = e := hp
    exact LinearMap.mem_range.mpr ⟨d, h1.trans h2⟩
  · obtain ⟨d, hd⟩ := LinearMap.mem_range.mp he
    let p : LinearMap.range (A.prod C) :=
      ⟨(A.prod C) d, LinearMap.mem_range.mpr ⟨d, rfl⟩⟩
    have hp : joinProj A C p = e := hd
    exact LinearMap.mem_range.mpr ⟨p, hp⟩

/-- Erste Komponente, eingeschränkt auf den Kern der Projektion. -/
noncomputable def joinKerFst (A : D →ₗ[F] W) (C : D →ₗ[F] E) :
    LinearMap.ker (joinProj A C) →ₗ[F] W :=
  (LinearMap.fst F W E).comp
    ((LinearMap.range (A.prod C)).subtype.comp (LinearMap.ker (joinProj A C)).subtype)

/-- Auf dem Kern der Projektion ist die erste Komponente injektiv. -/
theorem joinKerFst_injective (A : D →ₗ[F] W) (C : D →ₗ[F] E) :
    Function.Injective (joinKerFst A C) := by
  intro x y h
  have hx := LinearMap.mem_ker.mp x.2
  have hy := LinearMap.mem_ker.mp y.2
  have hx2 : x.1.1.2 = 0 := hx
  have hy2 : y.1.1.2 = 0 := hy
  have h1 : x.1.1.1 = y.1.1.1 := h
  exact Subtype.ext (Subtype.ext (Prod.ext h1 (hx2.trans hy2.symm)))

/-- Das Bild der ersten Komponente auf dem Kern ist `A (ker C)`. -/
theorem joinKerFst_range (A : D →ₗ[F] W) (C : D →ₗ[F] E) :
    LinearMap.range (joinKerFst A C) = (LinearMap.ker C).map A := by
  refine Submodule.ext fun w => ⟨fun hw => ?_, fun hw => ?_⟩
  · obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hw
    obtain ⟨d, hd⟩ := LinearMap.mem_range.mp x.1.2
    have hf := congrArg (fun q : W × E => q.1) hd
    have hs := congrArg (fun q : W × E => q.2) hd
    have h1 : A d = x.1.1.1 := hf
    have h2 : C d = x.1.1.2 := hs
    have hk := LinearMap.mem_ker.mp x.2
    have h0 : x.1.1.2 = 0 := hk
    have hw1 : x.1.1.1 = w := hx
    exact Submodule.mem_map.mpr
      ⟨d, LinearMap.mem_ker.mpr (h2.trans h0), h1.trans hw1⟩
  · obtain ⟨d, hdC, hdA⟩ := Submodule.mem_map.mp hw
    have h0 : C d = 0 := LinearMap.mem_ker.mp hdC
    let p : LinearMap.range (A.prod C) :=
      ⟨(A.prod C) d, LinearMap.mem_range.mpr ⟨d, rfl⟩⟩
    have hp0 : joinProj A C p = 0 := h0
    have hp : p ∈ LinearMap.ker (joinProj A C) := LinearMap.mem_ker.mpr hp0
    have hq : joinKerFst A C ⟨p, hp⟩ = w := hdA
    exact LinearMap.mem_range.mpr ⟨⟨p, hp⟩, hq⟩

/-- Der Kern der Projektion ist linear isomorph zu `A (ker C)`. -/
noncomputable def joinKerEquiv (A : D →ₗ[F] W) (C : D →ₗ[F] E) :
    LinearMap.ker (joinProj A C) ≃ₗ[F] (LinearMap.ker C).map A :=
  (LinearEquiv.ofInjective (joinKerFst A C) (joinKerFst_injective A C)).trans
    (LinearEquiv.ofEq _ _ (joinKerFst_range A C))

/-- Rangformel, wenn nur der Definitionsbereich endlichdimensional ist.
Gerechnet wird im endlichdimensionalen Bild von `A.prod C`. -/
theorem prod_rank_of_finite [Module.Finite F D] (A : D →ₗ[F] W) (C : D →ₗ[F] E) :
    Module.finrank F (LinearMap.range (A.prod C)) =
      Module.finrank F ((LinearMap.ker C).map A) +
        Module.finrank F (LinearMap.range C) := by
  haveI i1 : Module.Finite F (LinearMap.range (A.prod C)) := inferInstance
  -- Rangsatz für die Projektion
  have h := LinearMap.finrank_range_add_finrank_ker (joinProj A C)
  have hr : Module.finrank F (LinearMap.range (joinProj A C)) =
      Module.finrank F (LinearMap.range C) := by
    rw [joinProj_range]
  have hk : Module.finrank F (LinearMap.ker (joinProj A C)) =
      Module.finrank F ((LinearMap.ker C).map A) :=
    (joinKerEquiv A C).finrank_eq
  omega

/-- Rangformel für `A.prod C` bei durchweg endlichdimensionalen Räumen. -/
theorem prod_rank [Module.Finite F D] [Module.Finite F W] [Module.Finite F E]
    (A : D →ₗ[F] W) (C : D →ₗ[F] E) :
    Module.finrank F (LinearMap.range (A.prod C)) =
      Module.finrank F ((LinearMap.ker C).map A) +
        Module.finrank F (LinearMap.range C) :=
  prod_rank_of_finite A C

end Join

end Gruppen2048.Binary.Third.Pairing.Fold
