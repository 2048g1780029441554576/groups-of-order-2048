module

public import Gruppen2048.CubicLineLaw

/-!
# Verschwinden auf dem Aufspann einer Tensorabbildung

Sei `t` eine Lösung des Tensorgesetzes. Liegt der Aufspann der Werte von `t`
im Graphen der Auswertung an `x`, so verschwindet `t x`. Annullieren alle
ersten Komponenten des Aufspanns die Vektoren `x` und `y`, so verschwindet die
Polarform von `t` an der Stelle `(x,y)`.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d : ℕ}

/-- Stimmen die ersten beiden Summanden überein, so verschwindet der dritte. -/
theorem spanVanish_cancel (p q r : F) (hq : q = p) (h : p + (q + r) = 0) :
    r = 0 := by
  rw [hq] at h
  rcases scalar_cases p with rfl | rfl <;>
  rcases scalar_cases r with rfl | rfl <;>
  revert h <;> decide

/-- Verschwindet der mittlere Summand, so stimmen die beiden anderen überein. -/
theorem spanVanish_solve (p q r : F) (hq : q = 0) (h : p + (q + r) = 0) :
    r = p := by
  rw [hq] at h
  rcases scalar_cases p with rfl | rfl <;>
  rcases scalar_cases r with rfl | rfl <;>
  revert h <;> decide

/-- Jeder Wert von `t` liegt im Aufspann. -/
theorem spanVanish_mem (t : TensorFn d) (x : Vec d) : t x ∈ tensorSpan t :=
  Submodule.subset_span ⟨x, rfl⟩

/-- Jeder Wert der Polarform liegt im Aufspann. -/
theorem spanVanish_pol_mem (t : TensorFn d) (x y : Vec d) :
    tensorPol t x y ∈ tensorSpan t := by
  change t (x + y) - t x - t y ∈ tensorSpan t
  exact Submodule.sub_mem _
    (Submodule.sub_mem _ (spanVanish_mem t (x + y)) (spanVanish_mem t x))
    (spanVanish_mem t y)

/-- Liegt der Aufspann im Graphen der Auswertung an `x`, so ist `t x = 0`. -/
theorem span_tensor_zero (t : TensorFn d) (ht : tensorLaw t) (x : Vec d)
    (h : ∀ p ∈ tensorSpan t, p.1 x = p.2) : t x = 0 := by
  -- Im Tensorgesetz heben sich die beiden Polaranteile auf.
  have h1 : ∀ z : Vec d, (t x).1 z = 0 := fun z =>
    spanVanish_cancel _ _ _ (h _ (spanVanish_pol_mem t x z)) (ht x z)
  have hf : (t x).1 = 0 := LinearMap.ext fun z => h1 z
  -- Die skalare Komponente ist der Wert der ersten Komponente an `x`.
  have hs : (t x).2 = 0 := (h (t x) (spanVanish_mem t x)).symm.trans (h1 x)
  exact Prod.ext hf hs

/-- Annulliert der Aufspann den Vektor `u`, so ist die erste Komponente von
`t u` durch die skalare Komponente der Polarform gegeben. -/
theorem spanVanish_fst (t : TensorFn d) (ht : tensorLaw t) (u : Vec d)
    (hu : ∀ p ∈ tensorSpan t, p.1 u = 0) (z : Vec d) :
    (t u).1 z = (tensorPol t u z).2 :=
  spanVanish_solve _ _ _ (hu _ (spanVanish_pol_mem t u z)) (ht u z)

/-- Annulliert der Aufspann die Vektoren `x` und `y`, so verschwindet die
Polarform an der Stelle `(x,y)`. -/
theorem span_polar_zero (t : TensorFn d) (ht : tensorLaw t) (hq : tensorIn t ⊤)
    (x y : Vec d) (hx : ∀ p ∈ tensorSpan t, p.1 x = 0)
    (hy : ∀ p ∈ tensorSpan t, p.1 y = 0) : tensorPol t x y = 0 := by
  -- Auch die Summe wird vom Aufspann annulliert.
  have hxy : ∀ p ∈ tensorSpan t, p.1 (x + y) = 0 := fun p hp => by
    rw [map_add, hx p hp, hy p hp, add_zero]
  -- Die skalare Polarform ist additiv, also auch die erste Komponente von `t`.
  have h1 : ∀ z : Vec d, (tensorPol t x y).1 z = 0 := by
    intro z
    rw [lineLaw_pol_fst, spanVanish_fst t ht (x + y) hxy z,
      spanVanish_fst t ht x hx z, spanVanish_fst t ht y hy z,
      lineLaw_pol_add t hq x y z, add_sub_cancel_left, sub_self]
  have hf : (tensorPol t x y).1 = 0 := LinearMap.ext fun z => h1 z
  -- Die skalare Komponente folgt aus dem Tensorgesetz für `x` und `y`.
  have hs : (tensorPol t x y).2 = 0 :=
    (spanVanish_fst t ht x hx y).symm.trans (hy (t x) (spanVanish_mem t x))
  exact Prod.ext hf hs

end Gruppen2048.Binary.Third
