module

public import Gruppen2048.CubicQuadratic

/-!
# Basiswechsel für Koeffizientenmatrizen quadratischer Abbildungen

Ein Paar linearer Automorphismen `P` (Quelle) und `Z` (Ziel) überführt die
quadratische Abbildung `diag a` in `x ↦ Z (diag a (P⁻¹ x))`. Deren Polarform
ist wieder biadditiv, also gehört zu ihr genau eine Koeffizientenmatrix
`changeColumns P Z a`. Weil eine Matrix durch ihre quadratische Abbildung
bestimmt ist, folgen die Wirkungsgesetze und die Additivität punktweise.
Eine Rangbedingung wird nirgends vorausgesetzt.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d h : ℕ}

/-- Die Koeffizientenmatrix nach Basiswechsel in Quelle und Ziel. -/
def changeColumns (P : Vec d ≃ₗ[F] Vec d) (Z : Vec h ≃ₗ[F] Vec h)
    (a : Pair d → Vec h) : Pair d → Vec h :=
  columns (fun x => Z (diag a (P.symm x)))

/-- Die quadratische Abbildung verschwindet im Nullpunkt. -/
private theorem changeAux_zero (a : Pair d → Vec h) : diag a 0 = 0 := by
  simp [diag, bil]

/-- Die quadratische Abbildung ist additiv in den Koeffizienten. -/
private theorem changeAux_add (a b : Pair d → Vec h) (x : Vec d) :
    diag (a + b) x = diag a x + diag b x := by
  simp only [diag, bil, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- Die quadratische Abbildung ist mit Differenzen der Koeffizienten
verträglich. -/
private theorem changeAux_sub (a b : Pair d → Vec h) (x : Vec d) :
    diag (a - b) x = diag a x - diag b x := by
  simp only [diag, bil, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

/-- Die Polarform der transportierten Abbildung ist die transportierte
Polarform. -/
private theorem changeAux_pol (P : Vec d ≃ₗ[F] Vec d) (Z : Vec h ≃ₗ[F] Vec h)
    (a : Pair d → Vec h) (x y : Vec d) :
    pol (fun t => Z (diag a (P.symm t))) x y =
      Z (pol (diag a) (P.symm x) (P.symm y)) := by
  simp only [pol, map_add, map_sub]

/-- Die neue Matrix stellt genau die transportierte Abbildung dar. -/
theorem diag_changeColumns (P : Vec d ≃ₗ[F] Vec d) (Z : Vec h ≃ₗ[F] Vec h)
    (a : Pair d → Vec h) :
    diag (changeColumns P Z a) = fun x => Z (diag a (P.symm x)) := by
  have h0 : (fun x => Z (diag a (P.symm x))) 0 = 0 := by
    change Z (diag a (P.symm 0)) = 0
    rw [map_zero P.symm, changeAux_zero, map_zero Z]
  have hpol : ∀ x y z : Vec d,
      pol (fun t => Z (diag a (P.symm t))) (x + y) z =
        pol (fun t => Z (diag a (P.symm t))) x z +
          pol (fun t => Z (diag a (P.symm t))) y z := by
    intro x y z
    rw [changeAux_pol P Z a (x + y) z, changeAux_pol P Z a x z,
      changeAux_pol P Z a y z, map_add P.symm, pol_diag_add, map_add Z]
  exact reconstruct (fun x => Z (diag a (P.symm x))) h0 hpol

/-- Punktweise Fassung von `diag_changeColumns`. -/
theorem changeColumns_apply (P : Vec d ≃ₗ[F] Vec d) (Z : Vec h ≃ₗ[F] Vec h)
    (a : Pair d → Vec h) (x : Vec d) :
    diag (changeColumns P Z a) x = Z (diag a (P.symm x)) :=
  congrFun (diag_changeColumns P Z a) x

/-- Verträglichkeit des Basiswechsels mit der quadratischen Abbildung. -/
theorem changeColumns_diag (P : Vec d ≃ₗ[F] Vec d) (Z : Vec h ≃ₗ[F] Vec h)
    (a : Pair d → Vec h) (x : Vec d) :
    diag (changeColumns P Z a) (P x) = Z (diag a x) := by
  rw [changeColumns_apply, LinearEquiv.symm_apply_apply]

/-- Auch die Polarformen entsprechen sich unter dem Basiswechsel. -/
theorem changeColumns_pol (P : Vec d ≃ₗ[F] Vec d) (Z : Vec h ≃ₗ[F] Vec h)
    (a : Pair d → Vec h) (x y : Vec d) :
    pol (diag (changeColumns P Z a)) (P x) (P y) = Z (pol (diag a) x y) := by
  rw [pol, pol, ← map_add P, changeColumns_diag P Z a (x + y),
    changeColumns_diag P Z a x, changeColumns_diag P Z a y,
    map_sub Z, map_sub Z]

/-- Die Verträglichkeit mit `P` und `Z` kennzeichnet die neue Matrix. -/
theorem eq_changeColumns_iff (P : Vec d ≃ₗ[F] Vec d) (Z : Vec h ≃ₗ[F] Vec h)
    (a b : Pair d → Vec h) :
    b = changeColumns P Z a ↔ ∀ x, diag b (P x) = Z (diag a x) := by
  constructor
  · intro hb x
    rw [hb]
    exact changeColumns_diag P Z a x
  · intro hb
    apply diag_injective
    funext y
    have hy := hb (P.symm y)
    rw [LinearEquiv.apply_symm_apply] at hy
    exact hy.trans (changeColumns_apply P Z a y).symm

/-- Der triviale Basiswechsel ändert die Matrix nicht. -/
theorem changeColumns_refl (a : Pair d → Vec h) :
    changeColumns (LinearEquiv.refl F (Vec d)) (LinearEquiv.refl F (Vec h)) a = a := by
  apply diag_injective
  funext x
  exact changeColumns_apply (LinearEquiv.refl F (Vec d)) (LinearEquiv.refl F (Vec h)) a x

/-- Nacheinander ausgeführte Basiswechsel setzen sich zusammen. -/
theorem changeColumns_trans (P P' : Vec d ≃ₗ[F] Vec d) (Z Z' : Vec h ≃ₗ[F] Vec h)
    (a : Pair d → Vec h) :
    changeColumns (P.trans P') (Z.trans Z') a =
      changeColumns P' Z' (changeColumns P Z a) := by
  apply diag_injective
  funext x
  have h1 := changeColumns_apply P' Z' (changeColumns P Z a) x
  rw [changeColumns_apply P Z a (P'.symm x)] at h1
  exact (changeColumns_apply (P.trans P') (Z.trans Z') a x).trans h1.symm

/-- Der Basiswechsel ist additiv in den Koeffizienten. -/
theorem changeColumns_add (P : Vec d ≃ₗ[F] Vec d) (Z : Vec h ≃ₗ[F] Vec h)
    (a b : Pair d → Vec h) :
    changeColumns P Z (a + b) = changeColumns P Z a + changeColumns P Z b := by
  apply diag_injective
  funext x
  rw [changeAux_add (changeColumns P Z a) (changeColumns P Z b) x,
    changeColumns_apply P Z (a + b) x, changeColumns_apply P Z a x,
    changeColumns_apply P Z b x, changeAux_add a b (P.symm x), map_add Z]

/-- Der Basiswechsel ist mit Differenzen verträglich. -/
theorem changeColumns_sub (P : Vec d ≃ₗ[F] Vec d) (Z : Vec h ≃ₗ[F] Vec h)
    (a b : Pair d → Vec h) :
    changeColumns P Z (a - b) = changeColumns P Z a - changeColumns P Z b := by
  apply diag_injective
  funext x
  rw [changeAux_sub (changeColumns P Z a) (changeColumns P Z b) x,
    changeColumns_apply P Z (a - b) x, changeColumns_apply P Z a x,
    changeColumns_apply P Z b x, changeAux_sub a b (P.symm x), map_sub Z]

/-- Der inverse Basiswechsel hebt den Basiswechsel auf. -/
theorem changeColumns_symm_left (P : Vec d ≃ₗ[F] Vec d) (Z : Vec h ≃ₗ[F] Vec h)
    (a : Pair d → Vec h) :
    changeColumns P.symm Z.symm (changeColumns P Z a) = a := by
  apply diag_injective
  funext x
  rw [changeColumns_apply P.symm Z.symm (changeColumns P Z a) x,
    LinearEquiv.symm_symm, changeColumns_diag P Z a x,
    LinearEquiv.symm_apply_apply]

/-- Der Basiswechsel hebt den inversen Basiswechsel auf. -/
theorem changeColumns_symm_right (P : Vec d ≃ₗ[F] Vec d) (Z : Vec h ≃ₗ[F] Vec h)
    (a : Pair d → Vec h) :
    changeColumns P Z (changeColumns P.symm Z.symm a) = a := by
  apply diag_injective
  funext x
  rw [changeColumns_apply P Z (changeColumns P.symm Z.symm a) x,
    changeColumns_diag P.symm Z.symm a x, LinearEquiv.apply_symm_apply]

/-- Der Basiswechsel als additiver Automorphismus des Raums aller
Koeffizientenmatrizen. -/
def changeColumnsEquiv (P : Vec d ≃ₗ[F] Vec d) (Z : Vec h ≃ₗ[F] Vec h) :
    (Pair d → Vec h) ≃+ (Pair d → Vec h) where
  toFun := changeColumns P Z
  invFun := changeColumns P.symm Z.symm
  left_inv := changeColumns_symm_left P Z
  right_inv := changeColumns_symm_right P Z
  map_add' := changeColumns_add P Z

end Gruppen2048.Binary.Third
