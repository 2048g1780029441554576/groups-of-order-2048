module

public import Gruppen2048.CubicFoldCoeff

/-! Träger und Zeilen einer Tensorabbildung werden unmittelbar an ihren
quadratischen Koeffizienten abgelesen. Das Erzeugnis der Werte ist das
Erzeugnis der Koeffizienten, und die Zeile zu einer Linearform entsteht
durch Auswerten dieser Form auf den Koeffizienten. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

open Gruppen2048.Binary.Third.Interval

variable {d : ℕ}

/-- Die aus einer Abbildung gewonnenen Koeffizienten liegen im Erzeugnis
ihrer Werte. -/
theorem extract_mem_span (t : TensorFn d) (p : Pair d) :
    extract t p ∈ tensorSpan t := by
  have h : ∀ x, t x ∈ tensorSpan t := fun x =>
    Submodule.subset_span (Set.mem_range_self x)
  simp only [extract,tensorPol]
  split
  · exact h _
  · exact Submodule.sub_mem _ (Submodule.sub_mem _ (h _) (h _)) (h _)

/-- Werte und Koeffizienten erzeugen denselben Unterraum. -/
theorem span_expand (a : ArrayQ d) :
    tensorSpan (expand a) = Submodule.span F (Set.range a) := by
  apply le_antisymm
  · -- Jeder Wert ist eine Linearkombination der Koeffizienten.
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,rfl⟩
    change (∑ p : Pair d, (x p.val.1 * x p.val.2) • a p) ∈
      Submodule.span F (Set.range a)
    exact Submodule.sum_mem _ fun p _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self p))
  · -- Jeder Koeffizient wird aus den Werten zurückgewonnen.
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p,rfl⟩
    change a p ∈ tensorSpan (expand a)
    have h := extract_mem_span (expand a) p
    rw [extract_expand] at h
    exact h

/-- Der Träger liegt genau dann in `L`, wenn alle Koeffizienten in `L`
liegen. -/
theorem span_expand_le (a : ArrayQ d) (L : Submodule F (Target d)) :
    tensorSpan (expand a) ≤ L ↔ ∀ p, a p ∈ L := by
  rw [span_expand,Submodule.span_le]
  constructor
  · intro h p
    exact h (Set.mem_range_self p)
  · rintro h _ ⟨p,rfl⟩
    exact h p

/-- Die Zeile zu einer Linearform besteht aus deren Werten auf den
Koeffizienten. -/
theorem row_expand (a : ArrayQ d) (h : tensorIn (expand a) ⊤)
    (u : Module.Dual F (Target d)) (p : Pair d) :
    tensorRowMap (expand a) h u p = fromField (u (a p)) := by
  -- Beide Koeffizientenspalten besitzen dieselbe quadratische Abbildung.
  have hrow : tensorRowMap (expand a) h u =
      fun q : Pair d => fromField (u (a q)) := by
    refine diag_injective (funext fun x => ?_)
    refine (tensorRowCoeffs_diag (expand a) h u x).trans ?_
    exact expand_form a (fromField.comp u) x
  exact congrFun hrow p

/-- In den linearen Koordinaten der zulässigen Tensoren gilt dieselbe
Formel auf den Klassen modulo dem Annihilator von `L`. -/
theorem coord_expand (P : First d) (L : Submodule F (Target d))
    (a : ArrayQ d) (ha : expand a ∈ family P L)
    (u : Module.Dual F (Target d)) (p : Pair d) :
    (coord P L ⟨expand a,ha⟩).val (L.dualAnnihilator.mkQ u) p =
      fromField (u (a p)) := by
  change rows L (expand a) ha.2.1 ha.2.2.2 (L.dualAnnihilator.mkQ u) p =
    fromField (u (a p))
  rw [rows_mk]
  exact row_expand a ha.2.1 u p

end Gruppen2048.Binary.Third.Pairing.Fold
