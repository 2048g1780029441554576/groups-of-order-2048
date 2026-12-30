module

public import Gruppen2048.CubicSpanAll

/-!
# Linearität und Injektivität der Zeilenabbildung

Die Zeilenabbildung `tensorRowMap t ht` hängt additiv und homogen von der
Tensorabbildung `t` ab und bestimmt diese eindeutig. Für die Injektivität
werden die Punkte des Zielraums durch elementare Koordinatenformen getrennt.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

variable {d : ℕ}

/-- Die quadratische Abbildung zum Bild einer Linearform unter der
Zeilenabbildung. -/
theorem row_map_diag (t : TensorFn d) (ht : tensorIn t ⊤)
    (φ : Module.Dual F (Target d)) (x : Vec d) :
    diag (tensorRowMap t ht φ) x = fromField (φ (t x)) :=
  tensorRowCoeffs_diag t ht φ x

/-- Die Zeilenabbildung ist additiv in der Tensorabbildung. -/
theorem row_add (t u : TensorFn d) (ht : tensorIn t ⊤) (hu : tensorIn u ⊤)
    (h : tensorIn (t + u) ⊤) :
    tensorRowMap (t + u) h = tensorRowMap t ht + tensorRowMap u hu := by
  refine LinearMap.ext fun φ => ?_
  rw [LinearMap.add_apply]
  -- Die Koeffizienten sind durch die quadratische Abbildung bestimmt.
  refine diag_injective (funext fun x => ?_)
  have hφ : φ ((t + u) x) = φ (t x) + φ (u x) :=
    LinearMap.map_add φ (t x) (u x)
  have hl : diag (tensorRowMap (t + u) h φ) x =
      fromField (φ (t x)) + fromField (φ (u x)) :=
    (row_map_diag (t + u) h φ x).trans
      ((congrArg (fun c : F => fromField c) hφ).trans
        (fromField.map_add (φ (t x)) (φ (u x))))
  have hr : diag (tensorRowMap t ht φ + tensorRowMap u hu φ) x =
      fromField (φ (t x)) + fromField (φ (u x)) :=
    (tensor_diag_add (tensorRowMap t ht φ) (tensorRowMap u hu φ) x).trans
      (congrArg₂ (fun v w : Vec 1 => v + w)
        (row_map_diag t ht φ x) (row_map_diag u hu φ x))
  exact hl.trans hr.symm

/-- Die Zeilenabbildung ist homogen in der Tensorabbildung. -/
theorem row_smul (c : F) (t : TensorFn d) (ht : tensorIn t ⊤)
    (h : tensorIn (c • t) ⊤) :
    tensorRowMap (c • t) h = c • tensorRowMap t ht := by
  refine LinearMap.ext fun φ => ?_
  rw [LinearMap.smul_apply]
  refine diag_injective (funext fun x => ?_)
  have hφ : φ ((c • t) x) = c • φ (t x) :=
    LinearMap.map_smul φ c (t x)
  have hl : diag (tensorRowMap (c • t) h φ) x = c • fromField (φ (t x)) :=
    (row_map_diag (c • t) h φ x).trans
      ((congrArg (fun a : F => fromField a) hφ).trans
        (fromField.map_smul c (φ (t x))))
  have hr : diag (c • tensorRowMap t ht φ) x = c • fromField (φ (t x)) :=
    (tensor_diag_smul c (tensorRowMap t ht φ) x).trans
      (congrArg (fun v : Vec 1 => c • v) (row_map_diag t ht φ x))
  exact hl.trans hr.symm

/-- Die Auswertung der ersten Komponente des Zielraums an einem Vektor. -/
noncomputable def rowEvalForm (v : Vec d) : Target d →ₗ[F] F where
  toFun w := w.1 v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Die zweite Komponente des Zielraums als Linearform. -/
noncomputable def rowSndForm : Target d →ₗ[F] F where
  toFun w := w.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Bei gleichen Zeilenabbildungen stimmen alle Linearformen auf den Werten
der beiden Tensorabbildungen überein. -/
theorem row_dual_eq (t u : TensorFn d) (ht : tensorIn t ⊤) (hu : tensorIn u ⊤)
    (h : tensorRowMap t ht = tensorRowMap u hu)
    (φ : Module.Dual F (Target d)) (x : Vec d) : φ (t x) = φ (u x) := by
  have hd : diag (tensorRowMap t ht φ) x = diag (tensorRowMap u hu φ) x :=
    congrArg
      (fun L : Module.Dual F (Target d) →ₗ[F] Coeffs d => diag (L φ) x) h
  have hf : fromField (φ (t x)) = fromField (φ (u x)) :=
    (row_map_diag t ht φ x).symm.trans (hd.trans (row_map_diag u hu φ x))
  -- Die Einbettung des Körpers in die Vektoren der Länge eins ist umkehrbar.
  have hs : toField (fromField (φ (t x))) = toField (fromField (φ (u x))) :=
    congrArg (fun v : Vec 1 => toField v) hf
  exact (toField_from (φ (t x))).symm.trans (hs.trans (toField_from (φ (u x))))

/-- Die Tensorabbildung ist durch ihre Zeilenabbildung eindeutig bestimmt. -/
theorem row_injective (t u : TensorFn d) (ht : tensorIn t ⊤)
    (hu : tensorIn u ⊤) (h : tensorRowMap t ht = tensorRowMap u hu) :
    t = u := by
  refine funext fun x => Prod.ext (LinearMap.ext fun v => ?_) ?_
  · -- Die erste Komponente wird an jedem Vektor ausgewertet.
    exact row_dual_eq t u ht hu h (rowEvalForm v) x
  · -- Die zweite Komponente ist selbst eine Linearform.
    exact row_dual_eq t u ht hu h rowSndForm x

end Gruppen2048.Binary.Third.Pairing.Fold
