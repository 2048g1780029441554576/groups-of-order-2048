module

public import Gruppen2048.CubicLineTensor

/-! Gleichheit und Transport der Tensoren mit eindimensionalem Träger.
Ein solcher Tensor bestimmt die Linearform `l` eindeutig und die Linearform
`b` bis auf Addition von `l`. Ein Basiswechsel wirkt durch Rückzug auf beiden
Linearformen, und die Fixpunkte lassen sich daran direkt ablesen. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d : ℕ}

/-! ### Hilfssätze -/

private theorem move_scalar_absorb :
    ∀ p t : F, (p + t) + t * (p + t) = p + t * p := by decide

private theorem move_scalar_cancel :
    ∀ p t : F, p = (p + t) + t := by decide

/-- Eine von null verschiedene Linearform nimmt den Wert eins an. -/
private theorem move_one_exists (l : Covec d) (h : l ≠ 0) :
    ∃ a, l a = 1 := by
  by_contra hn
  apply h
  refine LinearMap.ext fun x => ?_
  have hv : l x = 0 :=
    (scalar_cases (l x)).resolve_right fun hx => hn ⟨x, hx⟩
  exact hv

/-- Der Korrekturterm nimmt für `b ≠ 0` und `b ≠ l` den Wert eins an. -/
private theorem move_value_exists (l b : Covec d) (hb : b ≠ 0)
    (hl : b ≠ l) : ∃ x, b x + l x * b x = 1 := by
  by_contra hn
  have hz : ∀ x, b x + l x * b x = 0 := fun x =>
    (scalar_cases (b x + l x * b x)).resolve_right fun hx => hn ⟨x, hx⟩
  by_cases h0 : l = 0
  · -- Für `l = 0` ist der Korrekturterm gleich `b`.
    apply hb
    refine LinearMap.ext fun x => ?_
    have h1 := LinearMap.congr_fun h0 x
    have h2 : l x = 0 := h1
    have hv := hz x
    rw [h2, zero_mul, add_zero] at hv
    exact hv
  · -- Für `l ≠ 0` wird mit der Linearform null verglichen.
    obtain ⟨a, ha⟩ := move_one_exists l h0
    rcases (line_correction_zero_iff l b a ha).mp hz with h1 | h1
    · exact hb h1
    · exact hl h1

/-- In Charakteristik zwei lässt sich ein Summand auf die andere Seite
bringen. -/
private theorem move_add_swap (b c l : Covec d) (h : b = c + l) :
    c = b + l := by
  refine LinearMap.ext fun x => ?_
  have h1 := LinearMap.congr_fun h x
  have h2 : b x = c x + l x := h1
  have h3 : c x = b x + l x := by
    rw [h2]
    exact move_scalar_cancel (c x) (l x)
  exact h3

/-- Addition von `l` ändert den Korrekturterm nicht. -/
private theorem move_correction_of (l b c : Covec d)
    (h : b = c ∨ b = c + l) (x : Vec d) :
    b x + l x * b x = c x + l x * c x := by
  rcases h with h | h
  · rw [h]
  · have h1 := LinearMap.congr_fun h x
    have h2 : b x = c x + l x := h1
    rw [h2]
    exact move_scalar_absorb (c x) (l x)

/-! ### Hauptsätze -/

/-- Zwei Tensoren mit eindimensionalem Träger sind genau dann gleich, wenn
die Linearformen `l` übereinstimmen und sich die Linearformen `b` höchstens
um `l` unterscheiden. -/
theorem lineTensor_eq (l b l' b' : Covec d) (hb : b ≠ 0) (hl : b ≠ l) :
    lineTensor l b = lineTensor l' b' ↔ l = l' ∧ (b = b' ∨ b = b' + l) := by
  constructor
  · intro h
    -- Der skalare Anteil liefert gleiche Korrekturterme.
    have hs : ∀ y, b y + l y * b y = b' y + l' y * b' y := by
      intro y
      have hv : (lineTensor l b y).2 = (lineTensor l' b' y).2 := by rw [h]
      rw [lineTensor_snd, lineTensor_snd] at hv
      exact hv
    -- An einer Stelle mit Wert eins wird `l` abgelesen.
    obtain ⟨x, hx⟩ := move_value_exists l b hb hl
    have he : l = l' := by
      have hv : (lineTensor l b x).1 = (lineTensor l' b' x).1 := by rw [h]
      rw [lineTensor_fst, lineTensor_fst, ← hs x, hx, one_smul,
        one_smul] at hv
      exact hv
    refine ⟨he, ?_⟩
    rw [← he] at hs
    by_cases h0 : l = 0
    · left
      refine LinearMap.ext fun y => ?_
      have h1 := LinearMap.congr_fun h0 y
      have h2 : l y = 0 := h1
      have hv := hs y
      rw [h2, zero_mul, zero_mul, add_zero, add_zero] at hv
      exact hv
    · obtain ⟨a, ha⟩ := move_one_exists l h0
      exact (line_correction_iff l b b' a ha).mp hs
  · rintro ⟨he, h⟩
    rw [← he]
    funext x
    change (b x + l x * b x) • ((l,1) : Target d) =
      (b' x + l x * b' x) • ((l,1) : Target d)
    rw [move_correction_of l b b' h x]

/-- Ein Basiswechsel wirkt auf den Tensoren mit eindimensionalem Träger
durch Rückzug beider Linearformen. -/
theorem lineTensor_move (P : First d) (l b : Covec d) :
    tensorMove P (lineTensor l b) =
      lineTensor (pullForm P l) (pullForm P b) := by
  funext x
  change pullPair P
      ((b (P.symm x) + l (P.symm x) * b (P.symm x)) • ((l,1) : Target d)) =
    (b (P.symm x) + l (P.symm x) * b (P.symm x)) •
      ((pullForm P l,1) : Target d)
  refine (map_smul (pullPair P) _ _).trans ?_
  rfl

/-- Ein Basiswechsel hält den Tensor genau dann fest, wenn er `l` festhält
und `b` höchstens um `l` verschiebt. -/
theorem lineTensor_fixed (P : First d) (l b : Covec d) (hb : b ≠ 0)
    (hl : b ≠ l) :
    tensorMove P (lineTensor l b) = lineTensor l b ↔
      pullForm P l = l ∧ (pullForm P b = b ∨ pullForm P b = b + l) := by
  rw [lineTensor_move]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ :=
      (lineTensor_eq l b (pullForm P l) (pullForm P b) hb hl).mp h.symm
    refine ⟨h1.symm, ?_⟩
    rcases h2 with h2 | h2
    · exact Or.inl h2.symm
    · exact Or.inr (move_add_swap b (pullForm P b) l h2)
  · rintro ⟨h1, h2⟩
    refine ((lineTensor_eq l b (pullForm P l) (pullForm P b) hb hl).mpr
      ⟨h1.symm, ?_⟩).symm
    rcases h2 with h2 | h2
    · exact Or.inl h2.symm
    · exact Or.inr (move_add_swap (pullForm P b) b l h2)

end Gruppen2048.Binary.Third
