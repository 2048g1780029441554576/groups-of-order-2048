module

public import Gruppen2048.CubicPlaneForms
public import Mathlib.Tactic.Ring

/-!
# Koordinatenwechsel für Tensoren mit zweidimensionalem Träger

Die reine Form `pureTensor l g b` hängt nur von der durch `l` und `g`
aufgespannten Ebene und von `b` ab. Beide Formen sind mit Basiswechseln der
ersten Schicht verträglich.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d : ℕ}

/-- Die skalare Identität hinter der Scherung `g ↦ g + l`. -/
theorem planeChange_scalar (p q r s t : F) :
    (p * r) * s + (q * r) * t =
      ((p + q) * r) * s + (q * r) * (t + s) := by
  calc
    (p * r) * s + (q * r) * t
        = ((p * r) * s + (q * r) * t) + (q * r * s + q * r * s) := by
          rw [mixed_twice (q * r * s), add_zero]
    _ = ((p + q) * r) * s + (q * r) * (t + s) := by ring

/-- Die reine Form ist symmetrisch in den beiden Trägerformen. -/
theorem pureTensor_swap (l g b : Covec d) :
    pureTensor l g b = pureTensor g l b := by
  funext x
  exact Prod.ext (add_comm ((g x * b x) • l) ((l x * b x) • g)) rfl

/-- Die reine Form ändert sich nicht, wenn `l` zu `g` addiert wird. -/
theorem pureTensor_add (l g b : Covec d) :
    pureTensor l g b = pureTensor l (g + l) b := by
  funext x
  refine Prod.ext (LinearMap.ext fun y => ?_) rfl
  change (g x * b x) * l y + (l x * b x) * g y =
    ((g x + l x) * b x) * l y + (l x * b x) * (g y + l y)
  exact planeChange_scalar (g x) (l x) (b x) (l y) (g y)

/-- Ein Basiswechsel zieht alle drei Linearformen der reinen Form zurück. -/
theorem pureTensor_move (P : First d) (l g b : Covec d) :
    tensorMove P (pureTensor l g b) =
      pureTensor (pullForm P l) (pullForm P g) (pullForm P b) := by
  funext x
  refine Prod.ext (LinearMap.ext fun y => ?_) rfl
  rfl

/-- Die gemischte Form ist symmetrisch unter gleichzeitigem Tausch. -/
theorem mixedTensor_swap (l g a b : Covec d) :
    mixedTensor l g a b = mixedTensor g l b a := by
  unfold mixedTensor
  exact add_comm (lineTensor l a) (lineTensor g b)

/-- Ein Basiswechsel zieht alle vier Linearformen der gemischten Form
zurück. -/
theorem mixedTensor_move (P : First d) (l g a b : Covec d) :
    tensorMove P (mixedTensor l g a b) =
      mixedTensor (pullForm P l) (pullForm P g)
        (pullForm P a) (pullForm P b) := by
  unfold mixedTensor
  rw [← lineTensor_move P l a, ← lineTensor_move P g b]
  funext x
  exact map_add (pullPair P)
    (lineTensor l a (P.symm x)) (lineTensor g b (P.symm x))

/-- Das Erzeugnis zweier Linearformen besteht aus höchstens vier Elementen. -/
theorem planeChange_cases (l g m : Covec d)
    (hm : m ∈ Submodule.span F ({l,g} : Set (Covec d))) :
    m = 0 ∨ m = l ∨ m = g ∨ m = l + g := by
  obtain ⟨a, c, h⟩ := Submodule.mem_span_pair.mp hm
  rcases scalar_cases a with ha | ha
  · rcases scalar_cases c with hc | hc
    · simp only [ha, hc, zero_smul, add_zero] at h
      exact Or.inl h.symm
    · simp only [ha, hc, zero_smul, one_smul, zero_add] at h
      exact Or.inr (Or.inr (Or.inl h.symm))
  · rcases scalar_cases c with hc | hc
    · simp only [ha, hc, zero_smul, one_smul, add_zero] at h
      exact Or.inr (Or.inl h.symm)
    · simp only [ha, hc, one_smul] at h
      exact Or.inr (Or.inr (Or.inr h.symm))

/-- Je zwei verschiedene, von null verschiedene Formen der Ebene liefern
dieselbe reine Form. -/
theorem pureTensor_same (l g l' g' b : Covec d)
    (hl' : l' ≠ 0) (hg' : g' ≠ 0) (hne' : l' ≠ g')
    (hl : l' ∈ Submodule.span F ({l,g} : Set (Covec d)))
    (hg : g' ∈ Submodule.span F ({l,g} : Set (Covec d))) :
    pureTensor l' g' b = pureTensor l g b := by
  -- Die beiden Scherungen, jeweils auf die Ausgangsform zurückgeführt.
  have h1 : pureTensor l (l + g) b = pureTensor l g b := by
    rw [add_comm l g]
    exact (pureTensor_add l g b).symm
  have h2 : pureTensor g (l + g) b = pureTensor l g b :=
    (pureTensor_add g l b).symm.trans (pureTensor_swap g l b)
  rcases planeChange_cases l g l' hl with hx | hx | hx | hx
  · exact absurd hx hl'
  · -- Fall `l' = l`.
    rcases planeChange_cases l g g' hg with hy | hy | hy | hy
    · exact absurd hy hg'
    · exact absurd (hx.trans hy.symm) hne'
    · rw [hx, hy]
    · rw [hx, hy]
      exact h1
  · -- Fall `l' = g`.
    rcases planeChange_cases l g g' hg with hy | hy | hy | hy
    · exact absurd hy hg'
    · rw [hx, hy]
      exact pureTensor_swap g l b
    · exact absurd (hx.trans hy.symm) hne'
    · rw [hx, hy]
      exact h2
  · -- Fall `l' = l + g`.
    rcases planeChange_cases l g g' hg with hy | hy | hy | hy
    · exact absurd hy hg'
    · rw [hx, hy]
      exact (pureTensor_swap (l + g) l b).trans h1
    · rw [hx, hy]
      exact (pureTensor_swap (l + g) g b).trans h2
    · exact absurd (hx.trans hy.symm) hne'

end Gruppen2048.Binary.Third
