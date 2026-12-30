module

public import Gruppen2048.CubicFoldSystem
public import Mathlib.Tactic.Ring

/-! Die Bedingungen der Zählformel als Kern einer linearen Abbildung.
Paar- und Tripelgleichungen sowie die Fixpunktbedingung werden zu einer
einzigen Prüfabbildung `checkMap P` zusammengefasst. Für Koeffizientenfelder
mit Werten in `L` beschreibt ihr Kern genau den Lösungsraum `solutions P L`. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

variable {d : ℕ}

/-! ### Auswertung im Zielraum -/

theorem targetEval_add (u v : Target d) (x : Vec d) :
    (u + v).1 x = u.1 x + v.1 x := rfl

theorem targetEval_smul (c : F) (u : Target d) (x : Vec d) :
    (c • u).1 x = c * u.1 x := rfl

theorem targetSnd_add (u v : Target d) : (u + v).2 = u.2 + v.2 := rfl

theorem targetSnd_smul (c : F) (u : Target d) : (c • u).2 = c * u.2 := rfl

/-! ### Linearität der quadratischen und gemischten Koeffizienten -/

theorem square_add (a b : ArrayQ d) (i : Fin d) :
    square (a + b) i = square a i + square b i := rfl

theorem square_smul (c : F) (a : ArrayQ d) (i : Fin d) :
    square (c • a) i = c • square a i := rfl

theorem mixed_add (a b : ArrayQ d) (i j : Fin d) :
    mixed (a + b) i j = mixed a i j + mixed b i j := by
  unfold mixed
  split_ifs
  · rfl
  · rfl
  · exact (add_zero (0 : Target d)).symm

theorem mixed_smul (c : F) (a : ArrayQ d) (i j : Fin d) :
    mixed (c • a) i j = c • mixed a i j := by
  unfold mixed
  split_ifs
  · rfl
  · rfl
  · exact (smul_zero c).symm

/-! ### Paar- und Tripelgleichungen als Linearformen -/

theorem pairEq_add (a b : ArrayQ d) (i j : Fin d) :
    pairEq (a + b) i j = pairEq a i j + pairEq b i j := by
  simp only [pairEq, mixed_add, square_add, targetEval_add, targetSnd_add]
  ring

theorem pairEq_smul (c : F) (a : ArrayQ d) (i j : Fin d) :
    pairEq (c • a) i j = c • pairEq a i j := by
  simp only [pairEq, mixed_smul, square_smul, targetEval_smul, targetSnd_smul,
    smul_eq_mul]
  ring

theorem tripleEq_add (a b : ArrayQ d) (i j k : Fin d) :
    tripleEq (a + b) i j k = tripleEq a i j k + tripleEq b i j k := by
  simp only [tripleEq, mixed_add, targetEval_add]
  ring

theorem tripleEq_smul (c : F) (a : ArrayQ d) (i j k : Fin d) :
    tripleEq (c • a) i j k = c • tripleEq a i j k := by
  simp only [tripleEq, mixed_smul, targetEval_smul, smul_eq_mul]
  ring

/-- Die Paargleichung zu `(i,j)` als Linearform. -/
noncomputable def pairForm (i j : Fin d) : ArrayQ d →ₗ[F] F where
  toFun a := pairEq a i j
  map_add' a b := pairEq_add a b i j
  map_smul' c a := pairEq_smul c a i j

@[simp]
theorem pairForm_apply (i j : Fin d) (a : ArrayQ d) :
    pairForm i j a = pairEq a i j := rfl

/-- Die Tripelgleichung zu `(i,j,k)` als Linearform. -/
noncomputable def tripleForm (i j k : Fin d) : ArrayQ d →ₗ[F] F where
  toFun a := tripleEq a i j k
  map_add' a b := tripleEq_add a b i j k
  map_smul' c a := tripleEq_smul c a i j k

@[simp]
theorem tripleForm_apply (i j k : Fin d) (a : ArrayQ d) :
    tripleForm i j k a = tripleEq a i j k := rfl

/-! ### Das vollständige Gleichungssystem -/

/-- Streng aufsteigende Tripel von Indizes. -/
abbrev Triples (d : ℕ) :=
  {t : Fin d × Fin d × Fin d // t.1 < t.2.1 ∧ t.2.1 < t.2.2}

/-- Alle Paar- und Tripelgleichungen zugleich. -/
noncomputable def lawMap (d : ℕ) :
    ArrayQ d →ₗ[F] ((Fin d × Fin d → F) × (Triples d → F)) :=
  LinearMap.prod
    (LinearMap.pi fun p : Fin d × Fin d => pairForm p.1 p.2)
    (LinearMap.pi fun t : Triples d => tripleForm t.val.1 t.val.2.1 t.val.2.2)

@[simp]
theorem lawMap_fst (a : ArrayQ d) (p : Fin d × Fin d) :
    (lawMap d a).1 p = pairEq a p.1 p.2 := rfl

@[simp]
theorem lawMap_snd (a : ArrayQ d) (t : Triples d) :
    (lawMap d a).2 t = tripleEq a t.val.1 t.val.2.1 t.val.2.2 := rfl

theorem lawMap_eq_zero (a : ArrayQ d) :
    lawMap d a = 0 ↔ (∀ i j, pairEq a i j = 0) ∧
      ∀ i j k, i < j → j < k → tripleEq a i j k = 0 := by
  constructor
  · intro h
    have hp : (lawMap d a).1 = 0 := congrArg Prod.fst h
    have ht : (lawMap d a).2 = 0 := congrArg Prod.snd h
    refine ⟨fun i j => ?_, fun i j k hi hj => ?_⟩
    · have he := congrFun hp (i, j)
      exact he
    · have he := congrFun ht (⟨(i, j, k), hi, hj⟩ : Triples d)
      exact he
  · rintro ⟨hp, ht⟩
    refine Prod.ext (funext fun p => ?_) (funext fun t => ?_)
    · exact hp p.1 p.2
    · exact ht t.val.1 t.val.2.1 t.val.2.2 t.property.1 t.property.2

/-- Der Kern von `lawMap` beschreibt genau das Gesetz `tensorLaw`. -/
theorem lawMap_ker (a : ArrayQ d) :
    a ∈ LinearMap.ker (lawMap d) ↔ tensorLaw (expand a) := by
  rw [LinearMap.mem_ker, lawMap_eq_zero, law_system]

/-! ### Linearität des Basiswechsels -/

theorem pullPair_add (P : First d) (u v : Target d) :
    pullPair P (u + v) = pullPair P u + pullPair P v := by
  first
  | exact map_add (pullPair P) u v
  | rfl
  | exact Prod.ext (LinearMap.ext fun _ => rfl) rfl
  | simp [pullPair]

theorem pullPair_smul (P : First d) (c : F) (u : Target d) :
    pullPair P (c • u) = c • pullPair P u := by
  first
  | exact map_smul (pullPair P) c u
  | rfl
  | exact Prod.ext (LinearMap.ext fun _ => rfl) rfl
  | simp [pullPair]

theorem shiftedArray_add (P : First d) (a b : ArrayQ d) :
    shiftedArray P (a + b) = shiftedArray P a + shiftedArray P b := by
  funext p
  simp only [shiftedArray_apply, Pi.add_apply, pullPair_add, smul_add,
    Finset.sum_add_distrib]

theorem shiftedArray_smul (P : First d) (c : F) (a : ArrayQ d) :
    shiftedArray P (c • a) = c • shiftedArray P a := by
  funext p
  simp only [shiftedArray_apply, Pi.smul_apply, pullPair_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun q _ => smul_comm _ _ _

/-- Der Basiswechsel auf Koeffizientenfeldern als lineare Abbildung. -/
noncomputable def shiftMap (P : First d) : ArrayQ d →ₗ[F] ArrayQ d where
  toFun := shiftedArray P
  map_add' a b := shiftedArray_add P a b
  map_smul' c a := shiftedArray_smul P c a

@[simp]
theorem shiftMap_apply (P : First d) (a : ArrayQ d) :
    shiftMap P a = shiftedArray P a := rfl

/-- Die Abweichung eines Koeffizientenfeldes von der Invarianz unter `P`. -/
noncomputable def fixedMap (P : First d) : ArrayQ d →ₗ[F] ArrayQ d :=
  shiftMap P - LinearMap.id

@[simp]
theorem fixedMap_apply (P : First d) (a : ArrayQ d) :
    fixedMap P a = shiftedArray P a - a := rfl

theorem fixedMap_eq_zero (P : First d) (a : ArrayQ d) :
    fixedMap P a = 0 ↔ shiftedArray P a = a := by
  rw [fixedMap_apply]
  exact sub_eq_zero

/-- Der Kern von `fixedMap P` beschreibt die unter `P` festen Abbildungen. -/
theorem fixedMap_ker (P : First d) (a : ArrayQ d) :
    a ∈ LinearMap.ker (fixedMap P) ↔ tensorMove P (expand a) = expand a := by
  rw [LinearMap.mem_ker, fixedMap_eq_zero, shifted_iff]

/-! ### Die Prüfabbildung -/

/-- Gleichungssystem und Fixpunktbedingung in einer linearen Abbildung. -/
noncomputable def checkMap (P : First d) := (lawMap d).prod (fixedMap P)

@[simp]
theorem checkMap_apply (P : First d) (a : ArrayQ d) :
    checkMap P a = (lawMap d a, fixedMap P a) := rfl

theorem checkMap_eq_zero (P : First d) (a : ArrayQ d) :
    checkMap P a = 0 ↔
      ((∀ i j, pairEq a i j = 0) ∧
        ∀ i j k, i < j → j < k → tripleEq a i j k = 0) ∧
      shiftedArray P a = a := by
  constructor
  · intro h
    have hl : lawMap d a = 0 := congrArg Prod.fst h
    have hf : fixedMap P a = 0 := congrArg Prod.snd h
    exact ⟨(lawMap_eq_zero a).mp hl, (fixedMap_eq_zero P a).mp hf⟩
  · rintro ⟨hl, hf⟩
    have h1 : lawMap d a = 0 := (lawMap_eq_zero a).mpr hl
    have h2 : fixedMap P a = 0 := (fixedMap_eq_zero P a).mpr hf
    exact Prod.ext h1 h2

/-- Für Koeffizientenfelder mit Werten in `L` ist der Kern der Prüfabbildung
genau der Lösungsraum. -/
theorem checkMap_ker (P : First d) (L : Submodule F (Target d)) (a : ArrayQ d)
    (h : ∀ p, a p ∈ L) :
    a ∈ LinearMap.ker (checkMap P) ↔ a ∈ solutions P L := by
  rw [LinearMap.mem_ker, checkMap_eq_zero, mem_solutions, equations]
  exact and_congr_right fun _ => (and_iff_left h).symm

/-- Jede Lösung nimmt nur Werte in `L` an. -/
theorem solutions_values (P : First d) (L : Submodule F (Target d)) (a : ArrayQ d)
    (ha : a ∈ solutions P L) : ∀ p, a p ∈ L := by
  have he : equations P L a := (mem_solutions P L a).mp ha
  obtain ⟨_, _, hL⟩ := he
  exact hL

/-- Der Lösungsraum liegt stets im Kern der Prüfabbildung. -/
theorem solutions_le_ker (P : First d) (L : Submodule F (Target d)) :
    solutions P L ≤ LinearMap.ker (checkMap P) := by
  intro a ha
  exact (checkMap_ker P L a (solutions_values P L a ha)).mpr ha

/-- Lösungen sind die Kernelemente mit Werten in `L`. -/
theorem mem_solutions_iff_ker (P : First d) (L : Submodule F (Target d))
    (a : ArrayQ d) :
    a ∈ solutions P L ↔ a ∈ LinearMap.ker (checkMap P) ∧ ∀ p, a p ∈ L :=
  ⟨fun ha => ⟨solutions_le_ker P L ha, solutions_values P L a ha⟩,
    fun h => (checkMap_ker P L a h.2).mp h.1⟩

/-- Ohne Einschränkung des Zielraums ist der Kern der gesamte Lösungsraum. -/
theorem checkMap_ker_top (P : First d) :
    LinearMap.ker (checkMap P) = solutions P ⊤ :=
  Submodule.ext fun a => checkMap_ker P ⊤ a fun _ => Submodule.mem_top

/-- Die Dimension des Kerns ist die Dimension der vollen Familie. -/
theorem checkMap_ker_rank (P : First d) :
    Module.finrank F (LinearMap.ker (checkMap P)) =
      Module.finrank F (family P (⊤ : Submodule F (Target d))) := by
  rw [checkMap_ker_top, solutions_rank]

end Gruppen2048.Binary.Third.Pairing.Fold
