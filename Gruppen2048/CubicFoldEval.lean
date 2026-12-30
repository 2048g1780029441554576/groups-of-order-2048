module

public import Gruppen2048.CubicFoldDefs

/-! Die Summation über alle Tensoren mit Bild in L wird durch eine
Summation über kleine Hilfsmatrizen ersetzt. Die Bedingungen des Trägers K
bleiben bei der Subtraktion der Beiträge kleinerer Räume unverändert. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

open Gruppen2048.Binary.Third.Interval

variable {d : ℕ} (P : First d) (L K : Submodule F (Target d))

theorem below_zero : below P L K 0 =
    2 ^ (Module.finrank F (family P L) +
      Module.finrank F (Plane.planeRestrictions P K).dualAnnihilator) := by
  let := Fintype.ofFinite (family P L)
  unfold below
  simp only [price,total,ite_true,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  rw [← Nat.card_eq_fintype_card,card_eq_two_pow_finrank,pow_add]

theorem below_coord (k : ℕ) [Fintype (space P L)] :
    below P L K k =
      ∑ r : space P L, total (changeCoeffs P 1) (LinearMap.range r.val) (stable_space P L r)
        (Plane.planeRestrictions P K).dualAnnihilator k := by
  let := Fintype.ofFinite (family P L)
  unfold below
  apply Fintype.sum_equiv (coord P L).toEquiv
  intro t
  change price P L K k t = total _ (LinearMap.range (coord P L t).val)
    (stable_space P L (coord P L t)) _ k
  have replace (I J : Submodule F (Coeffs d))
      (hi : Stable (changeCoeffs P 1) I) (hj : Stable (changeCoeffs P 1) J)
      (he : I = J) (Y : Submodule F (Coval d)) :
      total (changeCoeffs P 1) I hi Y k = total (changeCoeffs P 1) J hj Y k := by
    subst J
    rfl
  exact replace _ _ _ _ (coord_range P L t).symm _

theorem below_sum (h : L ≤ K) (k : ℕ) (h0 : k ≠ 0) (h5 : k ≤ 5)
    [Fintype (Vec k →ₗ[F] Source L)] :
    (2^(k * Module.finrank F L) * 2^k) * (below P L K k * frames k k) =
      weighted (changeCoeffs P 1) (Plane.planeRestrictions P K) (space P L) (smallReps k) := by
  let := Fintype.ofFinite (family P L)
  let := Fintype.ofEquiv (family P L) (coord P L).toEquiv
  rw [below_coord P L K k,← source_finrank L]
  exact total_sum (changeCoeffs P 1) (changeColumnsEquiv P 1).injective
    (Plane.planeRestrictions P K) (space P L) (stable_space P L) (space_le P L h)
    (plane_stable P K) h0 h5

end Gruppen2048.Binary.Third.Pairing.Fold
