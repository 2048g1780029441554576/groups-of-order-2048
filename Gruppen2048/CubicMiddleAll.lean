module

public import Gruppen2048.CubicYSum
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Die mittlere Schicht durchläuft alle Teilräume

Der Raum `middleSpace s` hat stets die Dimension `e`, und jeder
`e`-dimensionale Teilraum der skalarwertigen Koeffizientenspalten
entsteht auf diese Weise aus einer linear unabhängigen Familie.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d e : ℕ}

/-- Punktweiser Übergang von Vektoren der Länge eins zu Skalaren. -/
def middleScalar : (Pair d → Vec 1) →ₗ[F] (Pair d → F) where
  toFun c := fun p => toField (c p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Der punktweise Übergang zu Skalaren ist injektiv. -/
theorem middleScalar_injective :
    Function.Injective (middleScalar (d := d)) := by
  intro x y hxy
  funext p
  exact toField_inj (congrFun hxy p)

/-- Die mittlere Schicht hat genau die Dimension `e`. -/
theorem middle_finrank (s : Family d e) :
    Module.finrank F (middleSpace s) = e := by
  unfold middleSpace
  rw [LinearMap.finrank_range_of_inj (middle_injective s),
    Module.finrank_linearMap]
  simp

/-- Jeder `e`-dimensionale Teilraum ist die mittlere Schicht einer Familie. -/
theorem middle_all (E : Submodule F (Pair d → Vec 1))
    (h : Module.finrank F E = e) :
    ∃ s : Family d e, middleSpace s = E := by
  -- Eine Basis von `E`, indiziert durch `Fin e`.
  have b := Module.finBasisOfFinrankEq F E h
  have hinj : Function.Injective
      ((middleScalar (d := d)).comp E.subtype) := by
    intro x y hxy
    exact Subtype.ext (middleScalar_injective hxy)
  -- Die skalaren Zeilen der Basisvektoren sind linear unabhängig.
  have hs : LinearIndependent F
      (fun i : Fin e => middleScalar (d := d) (b i).val) :=
    b.linearIndependent.map' ((middleScalar (d := d)).comp E.subtype)
      (LinearMap.ker_eq_bot.mpr hinj)
  let s : Family d e := ⟨fun i => middleScalar (d := d) (b i).val, hs⟩
  refine ⟨s, ?_⟩
  -- Alle Basisvektoren liegen im Bild, also auch ihr Erzeugnis.
  have htop : (⊤ : Submodule F E) ≤ (middleSpace s).comap E.subtype := by
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change (b i).val ∈ LinearMap.range (middleMap s)
    refine LinearMap.mem_range.mpr ⟨fromField.comp (coordForm i), ?_⟩
    funext p
    apply toField_inj
    rfl
  have hle : E ≤ middleSpace s := by
    intro x hx
    exact htop (Submodule.mem_top (x := (⟨x, hx⟩ : E)))
  -- Gleiche Dimension erzwingt Gleichheit.
  exact (Submodule.eq_of_le_of_finrank_eq hle
    (h.trans (middle_finrank s).symm)).symm

end Gruppen2048.Binary.Third
