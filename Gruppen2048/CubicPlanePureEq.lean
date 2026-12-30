module

public import Gruppen2048.CubicPlanePureSpan
public import Gruppen2048.CubicPlaneChanges

/-!
# Gleichheit reiner Tensoren

Zwei reine Tensoren mit zweidimensionalem Träger stimmen genau dann überein,
wenn ihre Trägerformen dieselbe Ebene aufspannen und ihre dritten Linearformen
gleich sind. Daraus folgt die Beschreibung der Basiswechsel, die einen reinen
Tensor festhalten.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d : ℕ}

/-- Liegt `(m,0)` im Erzeugnis von `(l,0)` und `(g,0)`, so liegt `m` im
Erzeugnis von `l` und `g`. -/
theorem pureEq_mem_fst (l g m : Covec d)
    (h : ((m, 0) : Target d) ∈
      Submodule.span F ({(l, 0), (g, 0)} : Set (Target d))) :
    m ∈ Submodule.span F ({l,g} : Set (Covec d)) := by
  obtain ⟨a, c, hac⟩ := Submodule.mem_span_pair.mp h
  have h1 := congrArg Prod.fst hac
  exact Submodule.mem_span_pair.mpr ⟨a, c, h1⟩

/-- Das Zurückziehen von Linearformen ist injektiv. -/
theorem pureEq_pull_inj (P : First d) {l g : Covec d}
    (h : pullForm P l = pullForm P g) : l = g := by
  apply LinearMap.ext
  intro x
  have hx := LinearMap.congr_fun h (P x)
  have hy : l (P.symm (P x)) = g (P.symm (P x)) := hx
  rw [LinearEquiv.symm_apply_apply P x] at hy
  exact hy

/-- Die Nullform wird auf die Nullform zurückgezogen. -/
theorem pureEq_pull_zero (P : First d) :
    pullForm P (0 : Covec d) = 0 := by
  apply LinearMap.ext
  intro x
  rfl

/-- Eine von null verschiedene Form bleibt beim Zurückziehen von null
verschieden. -/
theorem pureEq_pull_ne_zero (P : First d) {l : Covec d} (hl : l ≠ 0) :
    pullForm P l ≠ 0 := by
  intro h
  exact hl (pureEq_pull_inj P (h.trans (pureEq_pull_zero P).symm))

/-- Zwei reine Tensoren sind genau dann gleich, wenn die Trägerformen dieselbe
Ebene aufspannen und die dritten Linearformen übereinstimmen. -/
theorem pureTensor_eq (l g b l' g' b' : Covec d)
    (hl : l ≠ 0) (hg : g ≠ 0) (hne : l ≠ g) (hb : b ≠ 0)
    (hl' : l' ≠ 0) (hg' : g' ≠ 0) (hne' : l' ≠ g') (hb' : b' ≠ 0) :
    pureTensor l g b = pureTensor l' g' b' ↔
      l' ∈ Submodule.span F ({l,g} : Set (Covec d)) ∧
      g' ∈ Submodule.span F ({l,g} : Set (Covec d)) ∧ b' = b := by
  constructor
  · intro h
    -- Gleiche Tensoren haben gleiche Träger.
    have hs := congrArg tensorSpan h
    rw [pureTensor_span l g b hl hg hne hb,
      pureTensor_span l' g' b' hl' hg' hne' hb'] at hs
    have h1 : ((l', 0) : Target d) ∈
        Submodule.span F ({(l, 0), (g, 0)} : Set (Target d)) := by
      rw [hs]
      exact planeBasis_mem_left _ _
    have h2 : ((g', 0) : Target d) ∈
        Submodule.span F ({(l, 0), (g, 0)} : Set (Target d)) := by
      rw [hs]
      exact planeBasis_mem_right _ _
    have hm1 := pureEq_mem_fst l g l' h1
    have hm2 := pureEq_mem_fst l g g' h2
    -- Nach Angleichen der Ebene entscheidet die dritte Linearform.
    have hbb : pureTensor l g b = pureTensor l g b' :=
      h.trans (pureTensor_same l g l' g' b' hl' hg' hne' hm1 hm2)
    exact ⟨hm1, hm2, (pureTensor_inj l g hl hg hne hbb).symm⟩
  · rintro ⟨hm1, hm2, hbb⟩
    rw [hbb]
    exact (pureTensor_same l g l' g' b hl' hg' hne' hm1 hm2).symm

/-- Ein Basiswechsel hält den reinen Tensor genau dann fest, wenn er die Ebene
der Trägerformen und die dritte Linearform festhält. -/
theorem pureTensor_fixed (P : First d) (l g b : Covec d)
    (hl : l ≠ 0) (hg : g ≠ 0) (hne : l ≠ g) (hb : b ≠ 0) :
    tensorMove P (pureTensor l g b) = pureTensor l g b ↔
      pullForm P l ∈ Submodule.span F ({l,g} : Set (Covec d)) ∧
      pullForm P g ∈ Submodule.span F ({l,g} : Set (Covec d)) ∧
      pullForm P b = b := by
  have hne' : pullForm P l ≠ pullForm P g :=
    fun h => hne (pureEq_pull_inj P h)
  have hmain := pureTensor_eq l g b
    (pullForm P l) (pullForm P g) (pullForm P b) hl hg hne hb
    (pureEq_pull_ne_zero P hl) (pureEq_pull_ne_zero P hg) hne'
    (pureEq_pull_ne_zero P hb)
  rw [pureTensor_move P l g b]
  exact eq_comm.trans hmain

end Gruppen2048.Binary.Third
