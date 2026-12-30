module

public import Gruppen2048.CubicFoldDefs

/-! Die Preise wachsen monoton mit der erlaubten Dimension. Deshalb
vertauscht die abgeschnittene Differenz natürlicher Zahlen mit der Summe
über alle Tensoren der Familie und mit der Summe über alle Tensoren,
deren Träger genau L ist. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

open Gruppen2048.Binary.Third.Interval

/-! ### Endliche Summen natürlicher Zahlen -/

/-- Punktweise Differenzen und Subtrahenden ergeben zusammen die Summe
der Minuenden. -/
theorem sum_sub_add {ι : Type*} [Fintype ι] (f g : ι → ℕ) (h : ∀ i, g i ≤ f i) :
    (∑ i, (f i - g i)) + (∑ i, g i) = ∑ i, f i := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (h i))

/-- Bei punktweiser Ungleichung vertauscht die Differenz mit der Summe. -/
theorem sum_sub_of_le {ι : Type*} [Fintype ι] (f g : ι → ℕ) (h : ∀ i, g i ≤ f i) :
    (∑ i, (f i - g i)) = (∑ i, f i) - (∑ i, g i) := by
  have e := sum_sub_add f g h
  omega

/-- Eine punktweise Ungleichung überträgt sich auf die Summen. -/
theorem sum_le_of_le {ι : Type*} [Fintype ι] (f g : ι → ℕ) (h : ∀ i, g i ≤ f i) :
    (∑ i, g i) ≤ ∑ i, f i := by
  have e := sum_sub_add f g h
  omega

variable {d : ℕ} (P : First d) (L K : Submodule F (Target d))

/-! ### Voraussetzungen für die Zählformel -/

/-- Die Wirkung auf den Koeffizienten ist injektiv. -/
theorem change_injective :
    Function.Injective (changeCoeffs P 1 : Coeffs d →ₗ[F] Coeffs d) :=
  open Gruppen2048.Binary.Third.Intrinsic in (changeColumnsEquiv P 1).injective

/-- Der Raum der zulässigen Funktionale ist endlich. -/
theorem annihilator_finite :
    Finite (Plane.planeRestrictions P K).dualAnnihilator := by
  first
    | exact Finite.of_injective _
        (Module.finBasis F (Plane.planeRestrictions P K).dualAnnihilator).equivFun.injective
    | exact Module.finite_of_finite F

/-- Jedes zulässige Funktional verschwindet auf den Zeilen des Tensors. -/
theorem rows_le_ker (h : L ≤ K) (t : family P L)
    (y : (Plane.planeRestrictions P K).dualAnnihilator) :
    tensorRows t.val ≤ LinearMap.ker y.val := by
  have hr := space_le P L h (coord P L t)
  rw [coord_range] at hr
  have hy := y.property
  rw [Submodule.mem_dualAnnihilator] at hy
  exact fun x hx => LinearMap.mem_ker.mpr (hy x (hr hx))

/-! ### Der Preis eines einzelnen Tensors -/

/-- Der Preis zählt für jedes zulässige Funktional die stabilen Räume
bis zur Dimension n. -/
theorem price_eq_sum (h : L ≤ K) (n : ℕ) (hn : n ≤ 5) (t : family P L)
    [Fintype (Plane.planeRestrictions P K).dualAnnihilator] :
    price P L K n t =
      ∑ y : (Plane.planeRestrictions P K).dualAnnihilator,
        Nat.card (AtMost (sectionMap (changeCoeffs P 1) (tensorRows t.val)
          (LinearMap.ker y.val) (stable_rows P L t) (plane_stable P K y)) n) :=
  total_eq (changeCoeffs P 1) (change_injective P) (tensorRows t.val)
    (stable_rows P L t) (Plane.planeRestrictions P K).dualAnnihilator
    (rows_le_ker P L K h t) (plane_stable P K) n hn

/-- Der Zuwachs des Preises zählt genau die Räume der Dimension k+1. -/
theorem price_step (h : L ≤ K) (k : ℕ) (hk : k+1 ≤ 5) (t : family P L)
    [Fintype (Plane.planeRestrictions P K).dualAnnihilator] :
    price P L K (k+1) t - price P L K k t =
      ∑ y : (Plane.planeRestrictions P K).dualAnnihilator,
        Nat.card (Planes (sectionMap (changeCoeffs P 1) (tensorRows t.val)
          (LinearMap.ker y.val) (stable_rows P L t) (plane_stable P K y)) (k+1)) :=
  total_diff (changeCoeffs P 1) (change_injective P) (tensorRows t.val)
    (stable_rows P L t) (Plane.planeRestrictions P K).dualAnnihilator
    (rows_le_ker P L K h t) (plane_stable P K) k hk

/-- Der Preis wächst monoton mit der erlaubten Dimension. -/
theorem price_mono (h : L ≤ K) (k : ℕ) (hk : k+1 ≤ 5) (t : family P L) :
    price P L K k t ≤ price P L K (k+1) t := by
  have := annihilator_finite P K
  let := Fintype.ofFinite (Plane.planeRestrictions P K).dualAnnihilator
  rw [price_eq_sum P L K h (k+1) hk t, price_eq_sum P L K h k (by omega) t]
  simp only [atMost_succ, Finset.sum_add_distrib, Nat.le_add_right]

/-! ### Summen über Tensoren mit genauem Träger -/

/-- Die Summe der Zuwächse über alle Tensoren mit Träger L ist die
Differenz der beiden Gesamtsummen. -/
theorem price_diff (h : L ≤ K) (k : ℕ) (hk : k+1 ≤ 5) :
    (let := Fintype.ofFinite (Layer P L)
     ∑ t : Layer P L, (price P L K (k+1) t.val - price P L K k t.val)) =
      exactSpan P L K (k+1) - exactSpan P L K k :=
  @sum_sub_of_le (Layer P L) (Fintype.ofFinite (Layer P L))
    (fun t => price P L K (k+1) t.val) (fun t => price P L K k t.val)
    (fun t => price_mono P L K h k hk t.val)

/-- Auch die Summe über den genauen Träger wächst monoton. -/
theorem exactSpan_mono (h : L ≤ K) (k : ℕ) (hk : k+1 ≤ 5) :
    exactSpan P L K k ≤ exactSpan P L K (k+1) :=
  @sum_le_of_le (Layer P L) (Fintype.ofFinite (Layer P L))
    (fun t => price P L K (k+1) t.val) (fun t => price P L K k t.val)
    (fun t => price_mono P L K h k hk t.val)

/-! ### Summen über die ganze Familie -/

/-- Die Summe der Zuwächse über die ganze Familie ist die Differenz der
beiden Gesamtsummen. -/
theorem below_diff (h : L ≤ K) (k : ℕ) (hk : k+1 ≤ 5) :
    (let := Fintype.ofFinite (family P L)
     ∑ t : family P L, (price P L K (k+1) t - price P L K k t)) =
      below P L K (k+1) - below P L K k :=
  @sum_sub_of_le (family P L) (Fintype.ofFinite (family P L))
    (fun t => price P L K (k+1) t) (fun t => price P L K k t)
    (fun t => price_mono P L K h k hk t)

/-- Auch die Summe über die ganze Familie wächst monoton. -/
theorem below_mono (h : L ≤ K) (k : ℕ) (hk : k+1 ≤ 5) :
    below P L K k ≤ below P L K (k+1) :=
  @sum_le_of_le (family P L) (Fintype.ofFinite (family P L))
    (fun t => price P L K (k+1) t) (fun t => price P L K k t)
    (fun t => price_mono P L K h k hk t)

end Gruppen2048.Binary.Third.Pairing.Fold
