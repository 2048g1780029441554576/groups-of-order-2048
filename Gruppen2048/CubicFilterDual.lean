module

public import Gruppen2048.CubicFilter

/-!
# Annihilatoren im Quotienten und Einschränkungen der Linientensoren

Der auf den Quotienten `V ⧸ I` abgestiegene Annihilator von `N` ist der
Annihilator des Bildes von `N`. Für Linientensoren werden außerdem die
Einschränkungen an die dualen Parameter explizit beschrieben: Neben den
Verschiebungen unter `P` bleiben genau die Formen `lineForm l m`.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

/-! ### Annihilatoren und Dimensionen im Quotienten -/

section Quotient

variable {V : Type} [AddCommGroup V] [Module F V]

/-- Der abgestiegene Annihilator von `N` ist der Annihilator des Bildes
von `N` im Quotienten nach `I`. -/
theorem descended_ann (I N : Submodule F V) :
    descended I N.dualAnnihilator = (N.map I.mkQ).dualAnnihilator := by
  refine Submodule.ext fun y => ?_
  constructor
  · intro hy
    have h0 : pullQuot I y ∈ N.dualAnnihilator := hy
    have h1 : N ≤ LinearMap.ker (pullQuot I y) :=
      (mem_annihilator_iff_le_ker N (pullQuot I y)).mp h0
    refine (mem_annihilator_iff_le_ker (N.map I.mkQ) y).mpr ?_
    intro w hw
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hw
    have h2 : pullQuot I y x = 0 := LinearMap.mem_ker.mp (h1 hx)
    exact LinearMap.mem_ker.mpr h2
  · intro hy
    have h1 : N.map I.mkQ ≤ LinearMap.ker y :=
      (mem_annihilator_iff_le_ker (N.map I.mkQ) y).mp hy
    have h0 : pullQuot I y ∈ N.dualAnnihilator := by
      refine (mem_annihilator_iff_le_ker N (pullQuot I y)).mpr ?_
      intro x hx
      have h2 : y (I.mkQ x) = 0 :=
        LinearMap.mem_ker.mp (h1 (Submodule.mem_map.mpr ⟨x, hx, rfl⟩))
      exact LinearMap.mem_ker.mpr h2
    exact h0

/-- Für `I ≤ N` bleibt die Kodimension von `N` beim Übergang zum
Quotienten nach `I` erhalten. -/
theorem dim_difference [Module.Finite F V] (I N : Submodule F V) (h : I ≤ N) :
    Module.finrank F (V ⧸ I) - Module.finrank F (N.map I.mkQ) =
      Module.finrank F V - Module.finrank F N := by
  have h1 : Module.finrank F (N.map I.mkQ) + Module.finrank F I =
      Module.finrank F N :=
    Gruppen2048.Binary.Third.Interval.finrank_map_add I N h
  have h2 : Module.finrank F (V ⧸ I) + Module.finrank F I =
      Module.finrank F V :=
    Submodule.finrank_quotient_add_finrank I
  omega

end Quotient

/-! ### Rechnen in Charakteristik zwei -/

section CharTwo

variable {V : Type*} [AddCommGroup V] [Module F V]

/-- Über dem Körper mit zwei Elementen ist jeder Vektor zu sich selbst
entgegengesetzt. -/
theorem filterDual_add_self (v : V) : v + v = 0 := by
  have h2 : (1 : F) + 1 = 0 := by decide
  have h : ((1 : F) + 1) • v = v + v := by
    rw [add_smul, one_smul]
  rw [← h, h2, zero_smul]

/-- Über dem Körper mit zwei Elementen ist die Differenz gleich der Summe. -/
theorem filterDual_sub (a b : V) : a - b = b + a := by
  rw [sub_eq_iff_eq_add, add_right_comm, filterDual_add_self, zero_add]

end CharTwo

/-! ### Einschränkungen der Linientensoren -/

variable {d : ℕ}

/-- Der Zeilenraum ist in den Einschränkungen enthalten. -/
theorem restrictions_le (P : First d) (t : TensorFn d) :
    tensorRows t ≤ restrictions P t :=
  ((restrictions_le_iff P t (restrictions P t)).mp le_rfl).1

/-- Die Form `lineForm l m` als Differenz zweier Produktspalten. -/
theorem lineForm_eq_sub (l m : Covec d) :
    productCol l m - productCol m m = lineForm l m :=
  filterDual_sub (productCol l m) (productCol m m)

/-- Die Trägereinschränkung zu einem Vielfachen von `(l,1)` ist das
entsprechende Vielfache von `lineForm l m`. -/
theorem lineForm_smul_eq_sub (l m : Covec d) (c : F) :
    productCol (c • l) m - c • productCol m m = c • lineForm l m := by
  rw [productCol_smul, ← smul_sub]
  exact congrArg (fun a => c • a) (lineForm_eq_sub l m)

/-- Die Trägereinschränkungen des Linientensors werden von allen Formen
`lineForm l m` erzeugt. -/
theorem supportRows_lineTensor (l b : Covec d) (hb : b ≠ 0) (hl : b ≠ l) :
    supportRows (lineTensor l b) =
      Submodule.span F (Set.range (lineForm l)) := by
  apply le_antisymm
  · unfold supportRows
    rw [Submodule.span_le]
    rintro _ ⟨p, hp, m, rfl⟩
    rw [lineTensor_span l b hb hl] at hp
    -- Jedes Element des Trägers ist ein Vielfaches von `(l,1)`.
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hp
    have h2 : (c • ((l,1) : Target d)).2 = c := mul_one c
    have h : productCol (c • ((l,1) : Target d)).1 m -
        (c • ((l,1) : Target d)).2 • productCol m m = c • lineForm l m := by
      rw [h2]
      exact lineForm_smul_eq_sub l m c
    have hmem : c • lineForm l m ∈
        Submodule.span F (Set.range (lineForm l)) :=
      Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_range_self m))
    rw [← h] at hmem
    exact hmem
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨m, rfl⟩
    have hp : ((l,1) : Target d) ∈ tensorSpan (lineTensor l b) := by
      rw [lineTensor_span l b hb hl]
      exact Submodule.mem_span_singleton_self _
    have h0 := supportRow_mem hp m
    have h : productCol l m - (1 : F) • productCol m m ∈
        supportRows (lineTensor l b) := h0
    rw [one_smul, lineForm_eq_sub] at h
    exact h

/-- Der Zeilenraum des Linientensors liegt im Erzeugnis aller Formen
`lineForm l m`. -/
theorem lineTensor_rows_le (l b : Covec d) :
    tensorRows (lineTensor l b) ≤
      Submodule.span F (Set.range (lineForm l)) := by
  rw [lineTensor_rows]
  exact Submodule.span_mono
    (Set.singleton_subset_iff.mpr (Set.mem_range_self b))

/-- Die Einschränkungen eines Linientensors bestehen aus den Verschiebungen
unter `P` und dem Erzeugnis aller Formen `lineForm l m`. Sie hängen
insbesondere nicht von `b` ab. -/
theorem line_restrictions (P : First d) (l b : Covec d) (hb : b ≠ 0)
    (hl : b ≠ l) :
    restrictions P (lineTensor l b) =
      LinearMap.range
        ((changeCoeffs P 1 : Coeffs d →ₗ[F] Coeffs d) - LinearMap.id) ⊔
      Submodule.span F (Set.range (lineForm l)) := by
  apply le_antisymm
  · refine (restrictions_le_iff P (lineTensor l b) _).mpr
      ⟨(lineTensor_rows_le l b).trans le_sup_right, le_sup_left, ?_⟩
    rw [supportRows_lineTensor l b hb hl]
    exact le_sup_right
  · obtain ⟨_, hm, hs⟩ :=
      (restrictions_le_iff P (lineTensor l b)
        (restrictions P (lineTensor l b))).mp le_rfl
    rw [supportRows_lineTensor l b hb hl] at hs
    exact sup_le hm hs

end Gruppen2048.Binary.Third.Pairing
