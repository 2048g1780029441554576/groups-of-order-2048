module

public import Gruppen2048.CubicBase

/-! Übertragsformel für die dritte Schicht. Bits werden mengentheoretisch
in eine abelsche Gruppe gehoben. Die Abweichung von der Additivität ist ein
Übertrag mit Werten in den Verdopplungen. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d : ℕ} {M : Type} [AddCommGroup M]

/-- Hebung eines Bits: `0` geht auf `0`, `1` geht auf `a`. -/
def bitLift (a : M) (u : F) : M := if u = 0 then 0 else a

theorem bitLift_zero (a : M) : bitLift a (0 : F) = 0 := by
  unfold bitLift
  exact ite_eq_left rfl

theorem bitLift_one (a : M) : bitLift a (1 : F) = a := by
  have h : (1 : F) ≠ 0 := by decide
  unfold bitLift
  exact ite_eq_right h

/-- Der Übertrag für ein einzelnes Paar von Koordinaten. -/
theorem bitLift_carry (a : M) (ha : a + a + (a + a) = 0) (x y z t : F) :
    bitLift a (x * z) + bitLift a ((x + y) * t) - bitLift a (x * (z + t))
      - bitLift a (y * t) = bitLift (a + a) (x * y * t + x * z * t) := by
  have hF : ∀ u : F, u = 0 ∨ u = 1 := by decide
  have h2 : (1 + 1 : F) = 0 := by decide
  -- Nur im Fall x = y = t = 1, z = 0 wird die Voraussetzung `ha` gebraucht.
  rcases hF x with rfl | rfl <;> rcases hF y with rfl | rfl <;>
    rcases hF z with rfl | rfl <;> rcases hF t with rfl | rfl <;>
    simp only [mul_zero, mul_one, add_zero, zero_add, h2,
      bitLift_zero, bitLift_one] <;>
    first
    | abel1
    | (refine sub_eq_zero.mp ?_
       refine Eq.trans ?_ (neg_eq_zero.mpr ha)
       abel1)

/-- Hebung der Bilinearform mit Koeffizienten `v` auf geordneten Paaren. -/
def sectionLift (v : Pair d → M) (x y : Vec d) : M :=
  ∑ p : Pair d, bitLift (v p) (x p.val.1 * y p.val.2)

/-- Der Korand der gehobenen Form ist die Summe der einzelnen Überträge. -/
theorem sectionLift_delta (v : Pair d → M)
    (hv : ∀ p, v p + v p + (v p + v p) = 0) (x y z : Vec d) :
    sectionLift v x y + sectionLift v (x + y) z - sectionLift v x (y + z)
      - sectionLift v y z =
    ∑ p : Pair d, bitLift (v p + v p)
      (x p.val.1 * y p.val.1 * z p.val.2 + x p.val.1 * y p.val.2 * z p.val.2) := by
  simp only [sectionLift, Pi.add_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  -- Summandenweise gilt die Übertragsformel.
  exact Finset.sum_congr rfl fun p _ =>
    bitLift_carry (v p) (hv p) (x p.val.1) (y p.val.1) (y p.val.2) (z p.val.2)

end Gruppen2048.Binary.Third
