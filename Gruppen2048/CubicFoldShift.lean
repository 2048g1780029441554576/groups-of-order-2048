module

public import Gruppen2048.CubicFoldCoeff

/-! Basiswechsel der ersten Schicht auf Koeffizientenfeldern.
Die transportierte Abbildung zu `expand a` besitzt wieder ein eindeutig
bestimmtes Koeffizientenfeld `shiftedArray P a`. Dieses wird explizit durch die
Matrix von `changeCoeffs P 1` auf der Standardbasis angegeben.
Der Typ `First d` der Automorphismen von `Vec d` stammt aus den Importen. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

variable {d : ℕ}

open Classical in
/-- Der Standardbasisvektor zum Paar `b` im Raum der Koeffizienten. -/
noncomputable def shiftBasis (b : Pair d) : Coeffs d :=
  fun q => if b = q then fromField 1 else 0

open Classical in
/-- Das Koeffizientenfeld nach dem Basiswechsel `P`. -/
noncomputable def shiftedArray (P : First d) (a : ArrayQ d) (p : Pair d) : Target d :=
  ∑ b : Pair d,
    (toField (changeCoeffs P 1 (fun q => if b = q then fromField 1 else 0) p)) •
      pullPair P (a b)

/-- Fassung der Definition mit benannten Basisvektoren. -/
theorem shiftedArray_apply (P : First d) (a : ArrayQ d) (p : Pair d) :
    shiftedArray P a p =
      ∑ b : Pair d, toField (changeCoeffs P 1 (shiftBasis b) p) • pullPair P (a b) :=
  rfl

theorem shiftBasis_self (b : Pair d) : shiftBasis b b = fromField 1 := by
  simp [shiftBasis]

theorem shiftBasis_ne (b p : Pair d) (hp : p ≠ b) : shiftBasis b p = 0 := by
  have hb : b ≠ p := fun h => hp h.symm
  simp [shiftBasis, hb]

/-- Der Basisvektor zu `b` stellt das Monom zum Paar `b` dar. -/
theorem diag_shiftBasis (b : Pair d) (x : Vec d) :
    toField (diag (shiftBasis b) x) = x b.val.1 * x b.val.2 := by
  have hs : (∑ p : Pair d, (x p.val.1 * x p.val.2) • shiftBasis b p) =
      (x b.val.1 * x b.val.2) • shiftBasis b b :=
    Fintype.sum_eq_single b fun p hp => by
      simp only [shiftBasis_ne b p hp, smul_zero]
  have h1 : toField (fromField 1) = 1 := by
    first
    | rfl
    | simp [toField, fromField]
  change toField (∑ p : Pair d, (x p.val.1 * x p.val.2) • shiftBasis b p) = _
  rw [hs, shiftBasis_self]
  simp only [map_smul, h1, smul_eq_mul, mul_one]

/-- Die Spalte zu `b` der Matrix des Basiswechsels stellt das
zurückgezogene Monom zum Paar `b` dar. -/
theorem shifted_weight (P : Vec d ≃ₗ[F] Vec d) (b : Pair d) (x : Vec d) :
    ∑ p : Pair d, (x p.val.1 * x p.val.2) *
        toField (changeCoeffs P 1 (shiftBasis b) p) =
      (P.symm x) b.val.1 * (P.symm x) b.val.2 := by
  have h : diag (changeCoeffs P 1 (shiftBasis b)) x =
      diag (shiftBasis b) (P.symm x) :=
    (changeColumns_apply P (1 : Vec 1 ≃ₗ[F] Vec 1) (shiftBasis b) x).trans
      (scalarEquiv_triv (1 : Vec 1 ≃ₗ[F] Vec 1) _)
  have hs : toField (diag (changeCoeffs P 1 (shiftBasis b)) x) =
      ∑ p : Pair d, (x p.val.1 * x p.val.2) *
        toField (changeCoeffs P 1 (shiftBasis b) p) := by
    change toField (∑ p : Pair d,
      (x p.val.1 * x p.val.2) • changeCoeffs P 1 (shiftBasis b) p) = _
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [← hs, h, diag_shiftBasis]

/-- Der Rückzug im Zielraum vertauscht mit Linearkombinationen. -/
theorem pullPair_combination (P : Vec d ≃ₗ[F] Vec d) (c : Pair d → F) (a : ArrayQ d) :
    pullPair P (∑ b : Pair d, c b • a b) = ∑ b : Pair d, c b • pullPair P (a b) := by
  first
  | simp only [map_sum, map_smul]
  | (let L : Target d →ₗ[F] Target d :=
      { toFun := fun v => pullPair P v
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
     change L (∑ b : Pair d, c b • a b) = ∑ b : Pair d, c b • L (a b)
     simp only [map_sum, map_smul])

/-- Das Transformationsgesetz: `shiftedArray P a` stellt die mit `P`
transportierte Abbildung dar. -/
theorem expand_shifted (P : First d) (a : ArrayQ d) :
    expand (shiftedArray P a) = tensorMove P (expand a) := by
  funext x
  -- Die Koeffizienten vor einem festen Zielwert werden zusammengefasst.
  have hb (b : Pair d) :
      ∑ p : Pair d, ((x p.val.1 * x p.val.2) *
          toField (changeCoeffs P 1 (shiftBasis b) p)) • pullPair P (a b) =
        ((P.symm x) b.val.1 * (P.symm x) b.val.2) • pullPair P (a b) := by
    rw [← Finset.sum_smul, shifted_weight]
  have hr : tensorMove P (expand a) x =
      ∑ b : Pair d, ((P.symm x) b.val.1 * (P.symm x) b.val.2) • pullPair P (a b) :=
    pullPair_combination P (fun b => (P.symm x) b.val.1 * (P.symm x) b.val.2) a
  rw [hr]
  change (∑ p : Pair d, (x p.val.1 * x p.val.2) •
    ∑ b : Pair d, toField (changeCoeffs P 1 (shiftBasis b) p) • pullPair P (a b)) = _
  simp only [Finset.smul_sum, smul_smul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ => hb b)

/-- Die transportierte Abbildung ist genau dann unverändert, wenn ihr
Koeffizientenfeld ein Fixpunkt ist. -/
theorem shifted_iff (P : First d) (a : ArrayQ d) :
    tensorMove P (expand a) = expand a ↔ shiftedArray P a = a := by
  rw [← expand_shifted P a]
  exact expand_injective.eq_iff

/-- Das neue Koeffizientenfeld ist durch die transportierte Abbildung
eindeutig bestimmt. -/
theorem eq_shifted_iff (P : First d) (a b : ArrayQ d) :
    expand b = tensorMove P (expand a) ↔ b = shiftedArray P a := by
  rw [← expand_shifted P a]
  exact expand_injective.eq_iff

/-- Auslesen der transportierten Abbildung ergibt das neue Koeffizientenfeld. -/
theorem extract_shifted (P : First d) (a : ArrayQ d) :
    extract (tensorMove P (expand a)) = shiftedArray P a := by
  rw [← expand_shifted P a, extract_expand]

/-- Fixpunktkriterium für eine beliebige quadratische Abbildung. -/
theorem move_fixed_iff (P : First d) (t : TensorFn d) (hq : tensorIn t ⊤) :
    tensorMove P t = t ↔ shiftedArray P (extract t) = extract t := by
  have h := shifted_iff P (extract t)
  rwa [expand_extract t hq] at h

end Gruppen2048.Binary.Third.Pairing.Fold
