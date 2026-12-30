module

public import Gruppen2048.CubicProduct
public import Mathlib.LinearAlgebra.Prod

/-!
# Die duale Beschreibung der Bewegung

Eine Linearform y auf den Koeffizienten verschwindet genau dann auf dem Bild
von `motionMap`, wenn sie auf den Verschiebungen durch U verschwindet und
wenn ihre Bilinearform `dualForm y` eine Bedingung an die Linearformen
`leg B w` erfüllt. Der Beweis zerlegt T in Abbildungen vom Rang eins.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d e : ℕ}

/-- Die Linearform x ↦ B x w zu einem festen Vektor w der mittleren Schicht. -/
def leg (B : ActionData d e 1) (w : Vec e) : Covec d := (scalarAction B).flip w

/-- Die Werte von `leg`. -/
theorem leg_apply (B : ActionData d e 1) (w : Vec e) (x : Vec d) :
    leg B w x = toField (B x w) := rfl

/-- Im Körper mit zwei Elementen ist jedes Element zu sich selbst invers. -/
theorem tensor_add_self (c : F) : c + c = 0 := by
  rcases scalar_cases c with rfl | rfl
  · exact add_zero 0
  · decide

/-- Eine Summe zweier Skalare verschwindet genau bei Gleichheit. -/
theorem tensor_add_eq_zero (a b : F) : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    calc
      a = a + (b + b) := by rw [tensor_add_self b, add_zero]
      _ = (a + b) + b := (add_assoc a b b).symm
      _ = b := by rw [h, zero_add]
  · intro h
    rw [h]
    exact tensor_add_self b

/-- Die quadratische Abbildung ist homogen in den Koeffizienten. -/
theorem tensor_diag_smul (c : F) (a : Pair d → Vec 1) (x : Vec d) :
    diag (c • a) x = c • diag a x := by
  rcases scalar_cases c with rfl | rfl
  · simp only [zero_smul, diag_zero]
  · simp only [one_smul]

/-- Jeder Vektor ist die Summe seiner Koordinaten mal Einheitsvektoren. -/
theorem tensor_sum_unit (x : Vec d) : ∑ i : Fin d, x i • unit i = x := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · change x j * (if j = j then (1 : F) else 0) = x j
    rw [ite_eq_left rfl, mul_one]
  · intro i _ hij
    change x i * (if i = j then (1 : F) else 0) = 0
    rw [ite_eq_right hij, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Jede lineare Abbildung ist eine Summe von Abbildungen vom Rang eins. -/
theorem tensor_sum_rankOne (T : Vec d →ₗ[F] Vec e) :
    T = ∑ i : Fin d, LinearMap.smulRight (coordForm i) (T (unit i)) := by
  apply LinearMap.ext
  intro x
  calc
    T x = T (∑ i : Fin d, x i • unit i) := by rw [tensor_sum_unit]
    _ = ∑ i : Fin d, T (x i • unit i) := map_sum T _ _
    _ = (∑ i : Fin d, LinearMap.smulRight (coordForm i) (T (unit i))) x := by
      rw [LinearMap.sum_apply]
      exact Finset.sum_congr rfl
        fun i _ => LinearMap.map_smul T (x i) (unit i)

/-- Eine Linearform auf dem Raum der linearen Abbildungen verschwindet,
sobald sie auf allen Abbildungen vom Rang eins verschwindet. -/
theorem tensor_zero_of_rankOne (L : (Vec d →ₗ[F] Vec e) →ₗ[F] F)
    (h : ∀ (m : Covec d) (w : Vec e), L (LinearMap.smulRight m w) = 0)
    (T : Vec d →ₗ[F] Vec e) : L T = 0 := by
  rw [tensor_sum_rankOne T, map_sum]
  exact Finset.sum_eq_zero fun i _ => h (coordForm i) (T (unit i))

/-- Die Verschiebung durch eine Abbildung vom Rang eins, als Skalar. -/
theorem toField_motion_rankOne (s : Family d e) (S : Vec e →ₗ[F] Vec 1)
    (B : ActionData d e 1) (w : Vec e) (m : Covec d) (x : Vec d) :
    toField (motion s S B 0 (LinearMap.smulRight m w) x) =
      m x * toField (S w) + m x * toField (B x w) := by
  change toField ((0 : Vec e →ₗ[F] Vec 1) (quad s x) +
    (S (m x • w) + B x (m x • w))) = _
  simp only [LinearMap.zero_apply, map_add, zero_add, map_smul,
    smul_eq_mul]

/-- Die Koeffizienten der Verschiebung durch eine Abbildung vom Rang eins
sind Produkte von Linearformen. -/
theorem motionMap_rankOne (s : Family d e) (S : Vec e →ₗ[F] Vec 1)
    (B : ActionData d e 1) (w : Vec e) (m : Covec d) :
    motionMap s S B (0, LinearMap.smulRight m w) =
      productCol (leg B w) m + toField (S w) • productCol m m := by
  -- Quadrate von Skalaren fallen mit den Skalaren selbst zusammen.
  have key : ∀ a b c : F, c * a + c * b = b * c + a * (c * c) := by
    intro a b c
    rcases scalar_cases c with rfl | rfl
    · simp only [zero_mul, mul_zero, add_zero]
    · simp only [one_mul, mul_one]
      exact add_comm a b
  apply diag_injective
  funext x
  rw [diag_motionMap, diag_add, tensor_diag_smul, diag_productCol,
    diag_productCol]
  apply toField_inj
  have hright : toField (fromField (leg B w x * m x) +
      toField (S w) • fromField (m x * m x)) =
      leg B w x * m x + toField (S w) * (m x * m x) := by
    simp only [map_add, map_smul, toField_from, smul_eq_mul]
  exact (toField_motion_rankOne s S B w m x).trans
    ((key (toField (S w)) (toField (B x w)) (m x)).trans hright.symm)

/-- Der Wert einer Linearform auf einer Verschiebung vom Rang eins. -/
theorem dual_rankOne (s : Family d e) (S : Vec e →ₗ[F] Vec 1)
    (B : ActionData d e 1) (y : Coval d) (w : Vec e) (m : Covec d) :
    y (motionMap s S B (0, LinearMap.smulRight m w)) =
      dualForm y (leg B w) m + toField (S w) * dualForm y m m := by
  rw [motionMap_rankOne, map_add, map_smul, dualForm_apply, dualForm_apply,
    smul_eq_mul]

/-- Das Verschwinden auf einer Verschiebung vom Rang eins als Gleichung. -/
theorem dual_rankOne_iff (s : Family d e) (S : Vec e →ₗ[F] Vec 1)
    (B : ActionData d e 1) (y : Coval d) (w : Vec e) (m : Covec d) :
    y (motionMap s S B (0, LinearMap.smulRight m w)) = 0 ↔
      dualForm y (leg B w) m = toField (S w) * dualForm y m m := by
  rw [dual_rankOne]
  exact tensor_add_eq_zero _ _

/-- Das Verschwinden auf allen Verschiebungen durch T allein. -/
theorem dual_right_iff (s : Family d e) (S : Vec e →ₗ[F] Vec 1)
    (B : ActionData d e 1) (y : Coval d) :
    (∀ T : Vec d →ₗ[F] Vec e, y (motionMap s S B (0, T)) = 0) ↔
      ∀ (w : Vec e) (m : Covec d),
        dualForm y (leg B w) m = toField (S w) * dualForm y m m := by
  constructor
  · intro h w m
    exact (dual_rankOne_iff s S B y w m).mp (h (LinearMap.smulRight m w))
  · intro h T
    exact tensor_zero_of_rankOne
      (LinearMap.comp (LinearMap.comp y (motionMap s S B))
        (LinearMap.inr F (Vec e →ₗ[F] Vec 1) (Vec d →ₗ[F] Vec e)))
      (fun m w => (dual_rankOne_iff s S B y w m).mpr (h w m)) T

/-- Eine Linearform verschwindet genau dann auf allen Verschiebungen, wenn sie
auf den Verschiebungen durch U verschwindet und ihre Bilinearform die
Bedingung an die Linearformen `leg B w` erfüllt. -/
theorem dual_motion_iff (s : Family d e) (S : Vec e →ₗ[F] Vec 1)
    (B : ActionData d e 1) (y : Coval d) :
    (∀ (U : Vec e →ₗ[F] Vec 1) (T : Vec d →ₗ[F] Vec e),
        y (motionMap s S B (U, T)) = 0) ↔
      (∀ U : Vec e →ₗ[F] Vec 1, y (motionMap s S B (U, 0)) = 0) ∧
      (∀ (w : Vec e) (m : Covec d),
        dualForm y (leg B w) m = toField (S w) * dualForm y m m) := by
  constructor
  · intro h
    exact ⟨fun U => h U 0, (dual_right_iff s S B y).mp fun T => h 0 T⟩
  · rintro ⟨hU, hT⟩ U T
    have hs : ((U, T) : (Vec e →ₗ[F] Vec 1) × (Vec d →ₗ[F] Vec e)) =
        (U, 0) + (0, T) := by
      rw [Prod.mk_add_mk, add_zero, zero_add]
    rw [hs, map_add, map_add, hU U, zero_add]
    exact (dual_right_iff s S B y).mpr hT T

end Gruppen2048.Binary.Third
