module

public import Gruppen2048.CubicPairingAllowed
public import Gruppen2048.CubicLineSupport

/-!
# Lineare Lifts im Spann einer Tensorabbildung

Es sei `T` eine lineare Abbildung mit Werten in `tensorSpan t`. Stellt die
Koeffizientenspalte `a` die skalare quadratische Abbildung
`x ↦ (T x).1 x + (T x).2` dar, so liegt `a` in `supportRows t`. Zum Beweis wird
`T` in der Standardbasis entwickelt; jeder Basisvektor liefert genau einen
Erzeuger von `supportRows t`.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

variable {d : ℕ}

/-- Auswertung der quadratischen Abbildung an einer festen Stelle, als lineare
Abbildung in den Koeffizienten. -/
noncomputable def spanLiftDiag (x : Vec d) : Coeffs d →ₗ[F] Vec 1 where
  toFun a := diag a x
  map_add' a b := tensor_diag_add a b x
  map_smul' := by
    intro c a
    change diag (c • a) x = c • diag a x
    rw [tensor_diag_smul]

/-- Die quadratische Abbildung einer endlichen Summe von Koeffizienten. -/
theorem spanLift_diag_sum (f : Fin d → Coeffs d) (x : Vec d) :
    diag (∑ i : Fin d, f i) x = ∑ i : Fin d, diag (f i) x :=
  map_sum (spanLiftDiag x) f Finset.univ

/-- Die Linearform `p ↦ p.1 y + p.2` auf dem Zielraum. -/
noncomputable def spanLiftEval (y : Vec d) : Target d →ₗ[F] F where
  toFun p := p.1 y + p.2
  map_add' := by
    intro p q
    change (p.1 y + q.1 y) + (p.2 + q.2) = (p.1 y + p.2) + (q.1 y + q.2)
    exact add_add_add_comm _ _ _ _
  map_smul' := by
    intro c p
    change c * p.1 y + c * p.2 = c * (p.1 y + p.2)
    exact (mul_add _ _ _).symm

/-- Entwicklung der ausgewerteten Abbildung `T` in der Standardbasis. -/
theorem spanLift_eval_sum (T : Vec d →ₗ[F] Target d) (x y : Vec d) :
    (T x).1 y + (T x).2 =
      ∑ i : Fin d, x i • ((T (unit i)).1 y + (T (unit i)).2) := by
  calc
    (T x).1 y + (T x).2 = ((spanLiftEval y).comp T) x := rfl
    _ = ((spanLiftEval y).comp T) (∑ i : Fin d, x i • unit i) := by
        rw [tensor_sum_unit x]
    _ = ∑ i : Fin d, ((spanLiftEval y).comp T) (x i • unit i) :=
        map_sum ((spanLiftEval y).comp T)
          (fun i : Fin d => (x i • unit i : Vec d)) Finset.univ
    _ = ∑ i : Fin d, x i • ((T (unit i)).1 y + (T (unit i)).2) :=
        Finset.sum_congr rfl fun i _ =>
          map_smul ((spanLiftEval y).comp T) (x i) (unit i)

/-- Skalare Identität in Charakteristik zwei mit `b * b = b`. -/
theorem spanLift_scalar (a s b : F) :
    a * b - s * (b * b) = b * (a + s) := by
  rcases scalar_cases a with rfl | rfl <;>
  rcases scalar_cases s with rfl | rfl <;>
  rcases scalar_cases b with rfl | rfl <;>
  decide

/-- Der Erzeuger von `supportRows` zu einem Zielwert und einer Koordinate. -/
noncomputable def spanLiftRow (p : Target d) (i : Fin d) : Coeffs d :=
  productCol p.1 (coordForm i) - p.2 • productCol (coordForm i) (coordForm i)

/-- Die quadratische Abbildung des Erzeugers `spanLiftRow p i`. -/
theorem spanLiftRow_diag (p : Target d) (i : Fin d) (x : Vec d) :
    diag (spanLiftRow p i) x = fromField (x i • (p.1 x + p.2)) := by
  have h : diag (spanLiftRow p i) x =
      diag (productCol p.1 (coordForm i)) x -
        p.2 • diag (productCol (coordForm i) (coordForm i)) x := by
    change spanLiftDiag x
        (productCol p.1 (coordForm i) -
          p.2 • productCol (coordForm i) (coordForm i)) =
      spanLiftDiag x (productCol p.1 (coordForm i)) -
        p.2 • spanLiftDiag x (productCol (coordForm i) (coordForm i))
    rw [map_sub, map_smul]
  rw [h, diag_productCol, diag_productCol]
  funext j
  change p.1 x * x i - p.2 * (x i * x i) = x i * (p.1 x + p.2)
  exact spanLift_scalar (p.1 x) p.2 (x i)

/-- Die Koeffizienten zu `T` sind die Summe der Erzeuger zu den Bildern der
Basisvektoren. -/
theorem spanLift_coeffs (T : Vec d →ₗ[F] Target d) (a : Coeffs d)
    (ha : ∀ x, diag a x = fromField ((T x).1 x + (T x).2)) :
    a = ∑ i : Fin d, spanLiftRow (T (unit i)) i := by
  -- Die Koeffizienten sind durch die quadratische Abbildung bestimmt.
  refine diag_injective (funext fun x => ?_)
  calc
    diag a x = fromField ((T x).1 x + (T x).2) := ha x
    _ = fromField
          (∑ i : Fin d, x i • ((T (unit i)).1 x + (T (unit i)).2)) :=
        congrArg (fun s : F => fromField s) (spanLift_eval_sum T x x)
    _ = ∑ i : Fin d,
          fromField (x i • ((T (unit i)).1 x + (T (unit i)).2)) :=
        map_sum fromField
          (fun i : Fin d => x i • ((T (unit i)).1 x + (T (unit i)).2))
          Finset.univ
    _ = ∑ i : Fin d, diag (spanLiftRow (T (unit i)) i) x :=
        Finset.sum_congr rfl fun i _ =>
          (spanLiftRow_diag (T (unit i)) i x).symm
    _ = diag (∑ i : Fin d, spanLiftRow (T (unit i)) i) x :=
        (spanLift_diag_sum (fun i : Fin d => spanLiftRow (T (unit i)) i) x).symm

/-- Nimmt `T` nur Werte in `tensorSpan t` an, so liegen die zugehörigen
Koeffizienten in `supportRows t`. -/
theorem span_lift (t : TensorFn d) (T : Vec d →ₗ[F] Target d)
    (hT : ∀ x, T x ∈ tensorSpan t) (a : Coeffs d)
    (ha : ∀ x, diag a x = fromField ((T x).1 x + (T x).2)) :
    a ∈ supportRows t := by
  rw [spanLift_coeffs T a ha]
  refine sum_mem fun i _ => ?_
  exact supportRow_mem (hT (unit i)) (coordForm i)

end Gruppen2048.Binary.Third.Pairing
