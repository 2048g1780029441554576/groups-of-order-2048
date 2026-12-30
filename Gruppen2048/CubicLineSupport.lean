module

public import Gruppen2048.CubicLineTensor
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Träger und Zeilenraum der Linientensoren

Für Linearformen `l` und `b` mit `b ≠ 0` und `b ≠ l` nimmt der Ausdruck
`b x + l x * b x` den Wert eins an. Der Tensor `lineTensor l b` hat dann den
eindimensionalen Träger, der von `(l,1)` erzeugt wird. Sein Zeilenraum wird
stets von der quadratischen Form `lineForm l b` erzeugt und ist unter den
genannten Voraussetzungen ebenfalls eindimensional.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d : ℕ}

/-! ### Der Träger -/

/-- Außer für `b = 0` und `b = l` nimmt der Korrekturterm den Wert eins an. -/
theorem lineTensor_exists (l b : Covec d) (hb : b ≠ 0) (hl : b ≠ l) :
    ∃ x, b x + l x * b x = 1 := by
  by_contra h
  have h0 : ∀ x, b x + l x * b x = 0 := fun x =>
    (scalar_cases (b x + l x * b x)).resolve_right (fun hx => h ⟨x, hx⟩)
  by_cases hz : l = 0
  · -- Für `l = 0` ist der Korrekturterm gleich `b`.
    apply hb
    refine LinearMap.ext fun x => ?_
    have h1 := LinearMap.congr_fun hz x
    have hlx : l x = 0 := h1
    have hv := h0 x
    rw [hlx, zero_mul, add_zero] at hv
    exact hv
  · -- Andernfalls gibt es eine Stelle mit `l a = 1`.
    have ha : ∃ a, l a = 1 := by
      by_contra hn
      apply hz
      refine LinearMap.ext fun a => ?_
      have hv : l a = 0 :=
        (scalar_cases (l a)).resolve_right (fun h1 => hn ⟨a, h1⟩)
      exact hv
    obtain ⟨a, ha⟩ := ha
    rcases (line_correction_zero_iff l b a ha).mp h0 with h1 | h1
    · exact hb h1
    · exact hl h1

/-- Der Träger des Linientensors ist die Gerade durch `(l,1)`. -/
theorem lineTensor_span (l b : Covec d) (hb : b ≠ 0) (hl : b ≠ l) :
    tensorSpan (lineTensor l b) =
      Submodule.span F {((l,1) : Target d)} := by
  apply le_antisymm
  · change Submodule.span F (Set.range (lineTensor l b)) ≤ _
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    change (b x + l x * b x) • ((l,1) : Target d) ∈
      Submodule.span F {((l,1) : Target d)}
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · refine Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    obtain ⟨x, hx⟩ := lineTensor_exists l b hb hl
    have ht : lineTensor l b x = ((l,1) : Target d) := by
      change (b x + l x * b x) • ((l,1) : Target d) = ((l,1) : Target d)
      rw [hx, one_smul]
    change ((l,1) : Target d) ∈
      Submodule.span F (Set.range (lineTensor l b))
    exact Submodule.subset_span ⟨x, ht⟩

/-! ### Der Zeilenraum -/

/-- Vertauschung von Skalar und Vektor der Länge eins. -/
theorem lineTensor_scalar_swap (v : Vec 1) (s : F) :
    toField v • fromField s = s • v := by
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  rw [hi]
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_comm (v 0) s

/-- Jedes lineare Bild des Linientensors gehört zu einem skalaren Vielfachen
von `lineForm l b`. Der Skalar ist der Wert an der Stelle `(l,1)`. -/
theorem lineTensor_factor (l b : Covec d) (U : Target d →ₗ[F] Vec 1)
    (x : Vec d) :
    diag (toField (U ((l,1) : Target d)) • lineForm l b) x =
      U (lineTensor l b x) := by
  have hU : U (lineTensor l b x) =
      (b x + l x * b x) • U ((l,1) : Target d) :=
    map_smul U (b x + l x * b x) ((l,1) : Target d)
  rw [tensor_diag_smul, lineForm_diag, hU]
  exact lineTensor_scalar_swap _ _

/-- Die Form `lineForm l b` liegt im Zeilenraum des Linientensors. -/
theorem lineForm_mem_rows (l b : Covec d) :
    lineForm l b ∈ tensorRows (lineTensor l b) := by
  refine (mem_tensorRows _ _).mpr
    ⟨fromField.comp (LinearMap.snd F (Covec d) F), fun x => ?_⟩
  change diag (lineForm l b) x = fromField (lineTensor l b x).2
  rw [lineForm_diag, lineTensor_snd]

/-- Der Zeilenraum des Linientensors wird von `lineForm l b` erzeugt. -/
theorem lineTensor_rows (l b : Covec d) :
    tensorRows (lineTensor l b) = Submodule.span F {lineForm l b} := by
  apply le_antisymm
  · intro a ha
    obtain ⟨U, hU⟩ := (mem_tensorRows _ a).mp ha
    -- Die Koeffizienten sind durch die quadratische Abbildung bestimmt.
    have hab : a = toField (U ((l,1) : Target d)) • lineForm l b :=
      diag_injective
        (funext fun x => (hU x).trans (lineTensor_factor l b U x).symm)
    rw [hab]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · exact Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr (lineForm_mem_rows l b))

/-- Alle linearen Bilder des Linientensors sind quadratische Abbildungen. -/
theorem lineTensor_inside (l b : Covec d) :
    tensorIn (lineTensor l b) ⊤ := by
  intro U
  exact ⟨toField (U ((l,1) : Target d)) • lineForm l b,
    Submodule.mem_top, fun x => lineTensor_factor l b U x⟩

/-- Außer für `b = 0` und `b = l` ist die Form `lineForm l b` nicht null. -/
theorem lineForm_ne_zero (l b : Covec d) (hb : b ≠ 0) (hl : b ≠ l) :
    lineForm l b ≠ 0 := by
  intro h0
  obtain ⟨x, hx⟩ := lineTensor_exists l b hb hl
  have hv := lineForm_diag l b x
  rw [h0, tensor_diag_zero, hx] at hv
  have h1 := congrFun hv 0
  have h2 : (0 : F) = 1 := h1
  exact absurd h2 (by decide)

/-- Der Zeilenraum des Linientensors ist eindimensional. -/
theorem lineTensor_rank (l b : Covec d) (hb : b ≠ 0) (hl : b ≠ l) :
    Module.finrank F (tensorRows (lineTensor l b)) = 1 := by
  rw [lineTensor_rows]
  exact finrank_span_singleton (lineForm_ne_zero l b hb hl)

end Gruppen2048.Binary.Third
