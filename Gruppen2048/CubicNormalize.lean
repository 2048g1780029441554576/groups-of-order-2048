module

public import Gruppen2048.CubicExtension

/-! Normalisierung von Koketten zu trilinearen Rändern. Ist der Rand einer
Kokette `c` trilinear, so ist `c` auf beiden Achsen konstant gleich `c 0 0`.
Nach Addition dieser Konstanten verschwindet die Kokette auf den Achsen,
ohne dass sich ihr Rand ändert. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d h : ℕ}

/-- In Charakteristik zwei folgt aus einer verschwindenden Summe die Gleichheit. -/
theorem vec_eq_of_add_eq_zero {a b : Vec h} (hab : a + b = 0) : a = b := by
  calc
    a = a + (b + b) := by rw [twice, add_zero]
    _ = (a + b) + b := (add_assoc a b b).symm
    _ = b := by rw [hab, zero_add]

/-! ### Trilineare Abbildungen verschwinden bei einem Nullargument -/

theorem isTri_apply_zero_left {f : Cubic d h} (hf : IsTri f) (y z : Vec d) :
    f 0 y z = 0 := by
  have hz := hf.left (0 : Vec d) 0 y z
  simpa only [add_zero, twice] using hz

theorem isTri_apply_zero_mid {f : Cubic d h} (hf : IsTri f) (x z : Vec d) :
    f x 0 z = 0 := by
  have hz := hf.mid x (0 : Vec d) 0 z
  simpa only [add_zero, twice] using hz

theorem isTri_apply_zero_right {f : Cubic d h} (hf : IsTri f) (x y : Vec d) :
    f x y 0 = 0 := by
  have hz := hf.right x y (0 : Vec d) 0
  simpa only [add_zero, twice] using hz

/-! ### Konstanz auf den Achsen -/

/-- Auswertung der Randgleichung bei `(x, 0, 0)`. -/
theorem cochain_apply_zero_right {f : Cubic d h} {c : Cochain d h}
    (hf : IsTri f) (hc : delta c = f) (x : Vec d) : c x 0 = c 0 0 := by
  have key : c x 0 + c (x + 0) 0 + c x (0 + 0) + c 0 0 = 0 := by
    have hz : delta c x 0 0 = f x 0 0 := by rw [hc]
    exact hz.trans (isTri_apply_zero_right hf x 0)
  simp only [add_zero, twice, zero_add] at key
  exact vec_eq_of_add_eq_zero key

/-- Auswertung der Randgleichung bei `(0, 0, x)`. -/
theorem cochain_apply_zero_left {f : Cubic d h} {c : Cochain d h}
    (hf : IsTri f) (hc : delta c = f) (x : Vec d) : c 0 x = c 0 0 := by
  have key : c 0 0 + c (0 + 0) x + c 0 (0 + x) + c 0 x = 0 := by
    have hz : delta c 0 0 x = f 0 0 x := by rw [hc]
    exact hz.trans (isTri_apply_zero_left hf 0 x)
  simp only [zero_add] at key
  rw [add_assoc (c 0 0) (c 0 x) (c 0 x), twice, add_zero] at key
  exact (vec_eq_of_add_eq_zero key).symm

/-! ### Die normalisierte Kokette -/

/-- Die konstante Kokette mit Wert `a`. -/
def constCochain (a : Vec h) : Cochain d h := fun _ _ => a

/-- Der Rand einer konstanten Kokette verschwindet. -/
theorem delta_constCochain (a : Vec h) :
    delta (constCochain a : Cochain d h) = 0 := by
  funext x y z
  change a + a + a + a = 0
  rw [twice, zero_add, twice]

/-- Normalisierung durch Addition des Wertes im Ursprung. -/
def normalizeCochain (c : Cochain d h) : Cochain d h :=
  fun x y => c x y + c 0 0

theorem normalizeCochain_apply (c : Cochain d h) (x y : Vec d) :
    normalizeCochain c x y = c x y + c 0 0 := rfl

theorem normalizeCochain_eq_add (c : Cochain d h) :
    normalizeCochain c = c + constCochain (c 0 0) := rfl

/-- Die Normalisierung ändert den Rand nicht. -/
theorem delta_normalizeCochain (c : Cochain d h) :
    delta (normalizeCochain c) = delta c := by
  rw [normalizeCochain_eq_add, delta_add, delta_constCochain, add_zero]

theorem normalizeCochain_zero_left {f : Cubic d h} {c : Cochain d h}
    (hf : IsTri f) (hc : delta c = f) (x : Vec d) :
    normalizeCochain c 0 x = 0 := by
  rw [normalizeCochain_apply, cochain_apply_zero_left hf hc x, twice]

theorem normalizeCochain_zero_right {f : Cubic d h} {c : Cochain d h}
    (hf : IsTri f) (hc : delta c = f) (x : Vec d) :
    normalizeCochain c x 0 = 0 := by
  rw [normalizeCochain_apply, cochain_apply_zero_right hf hc x, twice]

/-- Jeder trilineare Rand ist der Rand einer normalisierten Kokette. -/
theorem normalized_boundary {f : Cubic d h} (hf : IsTri f) (hb : Boundary f) :
    ∃ c : Cochain d h, delta c = f ∧ (∀ x, c 0 x = 0) ∧ (∀ x, c x 0 = 0) := by
  obtain ⟨c, hc⟩ := hb
  exact ⟨normalizeCochain c, (delta_normalizeCochain c).trans hc,
    normalizeCochain_zero_left hf hc, normalizeCochain_zero_right hf hc⟩

/-- Für trilineare Abbildungen genügt es, normalisierte Koketten zu betrachten. -/
theorem boundary_iff_normalized {f : Cubic d h} (hf : IsTri f) :
    Boundary f ↔
      ∃ c : Cochain d h, delta c = f ∧ (∀ x, c 0 x = 0) ∧ (∀ x, c x 0 = 0) := by
  constructor
  · exact normalized_boundary hf
  · rintro ⟨c, hc, _, _⟩
    exact ⟨c, hc⟩

/-! ### Koketten mit gleichem Rand -/

/-- Die Summe zweier Koketten mit gleichem Rand ist ein Kozykel. -/
theorem delta_add_eq_zero_of_eq {c c' : Cochain d h} (hcc : delta c = delta c') :
    delta (c + c') = 0 := by
  rw [delta_add, hcc, twice_cub]

/-- Die Addition eines Kozykels ändert den Rand nicht. -/
theorem delta_add_of_delta_eq_zero (c : Cochain d h) {a : Cochain d h}
    (ha : delta a = 0) : delta (c + a) = delta c := by
  rw [delta_add, ha, add_zero]

/-- Ist die Summe zweier Koketten ein Kozykel, so stimmen ihre Ränder überein. -/
theorem delta_eq_of_delta_add_eq_zero {c c' : Cochain d h}
    (hcc : delta (c + c') = 0) : delta c = delta c' := by
  rw [delta_add] at hcc
  calc
    delta c = delta c + (delta c' + delta c') := by rw [twice_cub, add_zero]
    _ = (delta c + delta c') + delta c' := (add_assoc _ _ _).symm
    _ = delta c' := by rw [hcc, zero_add]

/-- Zwei Koketten haben genau dann denselben Rand, wenn ihre Summe ein Kozykel ist. -/
theorem delta_eq_iff_delta_add_eq_zero {c c' : Cochain d h} :
    delta c = delta c' ↔ delta (c + c') = 0 :=
  ⟨delta_add_eq_zero_of_eq, delta_eq_of_delta_add_eq_zero⟩

end Gruppen2048.Binary.Third
