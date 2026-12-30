module

public import Gruppen2048.CubicPlaneValid
public import Gruppen2048.CubicPlaneMixedSpan
public import Gruppen2048.CubicPlanePureSpan

/-!
# Zeilenräume der Tensoren mit zweidimensionalem Träger

Für die reine und die gemischte Form liegt der Zeilenraum `tensorRows` im
Raum `supportRows`, der vom Träger des Tensors erzeugt wird. Dazu wird jede
Zeile explizit als Linearkombination zweier Produktformen geschrieben; diese
beiden Formen sind Erzeuger von `supportRows`.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

variable {d : ℕ}

/-! ### Rechnen in Charakteristik zwei -/

/-- Jeder Koeffizientenvektor ist zu sich selbst invers. -/
theorem planeRows_twice (c : Coeffs d) : c + c = 0 := by
  have h := add_smul (1 : F) (1 : F) c
  rw [mixed_twice (1 : F), zero_smul, one_smul] at h
  exact h.symm

/-- Die Form `lineForm l a` ist der Erzeuger von `supportRows` zum
Trägerelement `(l,1)` und zur Linearform `a`. -/
theorem planeRows_lineForm (l a : Covec d) :
    lineForm l a = productCol l a - (1 : F) • productCol a a := by
  rw [lineForm, one_smul, eq_sub_iff_add_eq,
    add_right_comm (productCol a a) (productCol l a) (productCol a a),
    planeRows_twice (productCol a a), zero_add]

/-! ### Erzeuger von `supportRows` -/

/-- Ein Trägerelement `(l,0)` liefert alle Produktspalten `productCol l m`. -/
theorem productCol_mem_support {t : TensorFn d} {l : Covec d}
    (hl : ((l, 0) : Target d) ∈ tensorSpan t) (m : Covec d) :
    productCol l m ∈ supportRows t := by
  have h : productCol l m - (0 : F) • productCol m m ∈ supportRows t :=
    supportRow_mem (t := t) (p := ((l, 0) : Target d)) hl m
  rw [zero_smul, sub_zero] at h
  exact h

/-- Ein Trägerelement `(l,1)` liefert alle Formen `lineForm l m`. -/
theorem lineForm_mem_support {t : TensorFn d} {l : Covec d}
    (hl : ((l, 1) : Target d) ∈ tensorSpan t) (m : Covec d) :
    lineForm l m ∈ supportRows t := by
  have h : productCol l m - (1 : F) • productCol m m ∈ supportRows t :=
    supportRow_mem (t := t) (p := ((l, 1) : Target d)) hl m
  rw [planeRows_lineForm l m]
  exact h

/-! ### Explizite Gestalt der Zeilen -/

/-- Jede Zeile des reinen Tensors ist eine Linearkombination von
`productCol g b` und `productCol l b`. -/
theorem pureTensor_row_form (l g b : Covec d) {c : Coeffs d}
    (hc : c ∈ tensorRows (pureTensor l g b)) :
    ∃ r s : F, c = r • productCol g b + s • productCol l b := by
  obtain ⟨U, hU⟩ := (mem_tensorRows _ c).mp hc
  -- Die Koeffizienten sind durch die quadratische Abbildung bestimmt.
  have h : c = toField (U ((l, 0) : Target d)) • productCol g b
      + toField (U ((g, 0) : Target d)) • productCol l b :=
    diag_injective
      (funext fun x => (hU x).trans (pureTensor_factor l g b U x).symm)
  exact ⟨toField (U ((l, 0) : Target d)),
    toField (U ((g, 0) : Target d)), h⟩

/-- Lineare Bilder des gemischten Tensors werden durch die beiden
Geradenformen dargestellt. -/
theorem mixedTensor_factor_lines (l g a b : Covec d)
    (U : Target d →ₗ[F] Vec 1) (x : Vec d) :
    diag (toField (U ((l, 1) : Target d)) • lineForm l a
        + toField (U ((g, 1) : Target d)) • lineForm g b) x =
      U (mixedTensor l g a b x) := by
  have h : diag (toField (U ((l, 1) : Target d)) • lineForm l a
        + toField (U ((g, 1) : Target d)) • lineForm g b) x =
      U (lineTensor l a x) + U (lineTensor g b x) := by
    rw [diag_add, lineTensor_factor l a U x, lineTensor_factor g b U x]
  exact h.trans (map_add U (lineTensor l a x) (lineTensor g b x)).symm

/-- Jede Zeile des gemischten Tensors ist eine Linearkombination von
`lineForm l a` und `lineForm g b`. -/
theorem mixedTensor_row_form (l g a b : Covec d) {c : Coeffs d}
    (hc : c ∈ tensorRows (mixedTensor l g a b)) :
    ∃ r s : F, c = r • lineForm l a + s • lineForm g b := by
  obtain ⟨U, hU⟩ := (mem_tensorRows _ c).mp hc
  have h : c = toField (U ((l, 1) : Target d)) • lineForm l a
      + toField (U ((g, 1) : Target d)) • lineForm g b :=
    diag_injective
      (funext fun x =>
        (hU x).trans (mixedTensor_factor_lines l g a b U x).symm)
  exact ⟨toField (U ((l, 1) : Target d)),
    toField (U ((g, 1) : Target d)), h⟩

/-! ### Die beiden Inklusionen -/

/-- Der Zeilenraum des reinen Tensors liegt im Raum der Trägerzeilen. -/
theorem pureTensor_rows_le (l g b : Covec d) (hl : l ≠ 0) (hg : g ≠ 0)
    (hne : l ≠ g) (hb : b ≠ 0) :
    tensorRows (pureTensor l g b) ≤ supportRows (pureTensor l g b) := by
  -- Beide Erzeuger der Ebene liegen im Träger.
  have h1 : ((l, 0) : Target d) ∈ tensorSpan (pureTensor l g b) := by
    rw [pureTensor_span l g b hl hg hne hb]
    exact planeBasis_mem_left ((l, 0) : Target d) ((g, 0) : Target d)
  have h2 : ((g, 0) : Target d) ∈ tensorSpan (pureTensor l g b) := by
    rw [pureTensor_span l g b hl hg hne hb]
    exact planeBasis_mem_right ((l, 0) : Target d) ((g, 0) : Target d)
  intro c hc
  obtain ⟨r, s, h⟩ := pureTensor_row_form l g b hc
  rw [h]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ r (productCol_mem_support h2 b))
    (Submodule.smul_mem _ s (productCol_mem_support h1 b))

/-- Der Zeilenraum des gemischten Tensors liegt im Raum der Trägerzeilen. -/
theorem mixedTensor_rows_le (l g a b : Covec d) (hne : l ≠ g)
    (ha : a ≠ 0) (hal : a ≠ l) (hb : b ≠ 0) (hbg : b ≠ g) :
    tensorRows (mixedTensor l g a b) ≤
      supportRows (mixedTensor l g a b) := by
  -- Beide Erzeuger der Ebene liegen im Träger.
  obtain ⟨h1, h2⟩ := mixedSpan_generators_mem l g a b hne ha hal hb hbg
  intro c hc
  obtain ⟨r, s, h⟩ := mixedTensor_row_form l g a b hc
  rw [h]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ r (lineForm_mem_support h1 a))
    (Submodule.smul_mem _ s (lineForm_mem_support h2 b))

end Gruppen2048.Binary.Third.Pairing
