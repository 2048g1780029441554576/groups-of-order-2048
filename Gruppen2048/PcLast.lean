module

public import Gruppen2048.PcProject

/-! Test auf das letzte Glied der unteren Exponent-2-Reihe.

Ist `π : G →* H` ein zentraler Lift mit Kern `{1, z}` und besteht das Glied
`series H i` nur aus `1` und `π y`, so ist `series G (i + 1)` genau dann
trivial, wenn `y` Quadrat 1 hat und mit allen Erzeugern vertauscht.
Dabei muss `y` selbst nicht in `series G i` liegen, sondern nur bis auf
den Faktor `z`. -/

@[expose] public section

namespace Gruppen2048.PC

/-! ### Zentralität an Erzeugern prüfen -/

/-- Vertauscht `y` mit allen Einträgen von `xs`, so auch mit jedem Bitwort. -/
theorem word_mul_comm_of_forall {G : Type} [Group G] {y : G} (xs : List G)
    (h : ∀ x ∈ xs, x * y = y * x) (n : ℕ) :
    word xs n * y = y * word xs n := by
  induction xs generalizing n with
  | nil => simp [word]
  | cons x xs ih =>
    have hx : x * y = y * x := h x (by simp)
    have hw : word xs (n >>> 1) * y = y * word xs (n >>> 1) :=
      ih (fun x' hx' => h x' (List.mem_cons_of_mem _ hx')) (n >>> 1)
    simp only [word]
    split
    · calc
        word xs (n >>> 1) * x * y = word xs (n >>> 1) * (x * y) := mul_assoc _ _ _
        _ = word xs (n >>> 1) * (y * x) := by rw [hx]
        _ = word xs (n >>> 1) * y * x := (mul_assoc _ _ _).symm
        _ = y * word xs (n >>> 1) * x := by rw [hw]
        _ = y * (word xs (n >>> 1) * x) := mul_assoc _ _ _
    · exact hw

/-- In einer präsentierten Gruppe ist ein Element genau dann zentral,
wenn es mit allen Erzeugern vertauscht. -/
theorem Presents.mem_center_iff {G : Type} [Group G] {rs : Code} {xs : List G}
    (hp : Presents rs xs) (y : G) :
    y ∈ Subgroup.center G ↔ ∀ x ∈ xs, x * y = y * x := by
  constructor
  · intro hy x _
    exact Subgroup.mem_center_iff.mp hy x
  · intro h
    refine Subgroup.mem_center_iff.mpr fun g => ?_
    obtain ⟨n, hn⟩ := hp.bij.2 g
    have hn' : word xs n.val = g := hn
    rw [← hn']
    exact word_mul_comm_of_forall xs h n.val

/-! ### Zentrale Lifts mit Kern der Ordnung 2 -/

/-- Zwei Elemente mit gleichem Bild unterscheiden sich höchstens um `z`. -/
theorem eq_or_eq_mul_of_map_eq {G H : Type} [Group G] [Group H]
    (π : G →* H) (z : G) (hk : ∀ u : G, π u = 1 ↔ u = 1 ∨ u = z)
    {u v : G} (h : π u = π v) : u = v ∨ u = z * v := by
  have h1 : π (u * v⁻¹) = 1 := by
    rw [map_mul, map_inv, h, mul_inv_cancel]
  rcases (hk _).mp h1 with h2 | h2
  · exact Or.inl (mul_inv_eq_one.mp h2)
  · exact Or.inr (mul_inv_eq_iff_eq_mul.mp h2)

/-- Ein zentraler Faktor mit Quadrat 1 ändert das Quadrat nicht. -/
theorem central_mul_sq {G : Type} [Group G] {z : G} (hz : z ^ 2 = 1)
    (hc : z ∈ Subgroup.center G) (v : G) : (z * v) ^ 2 = v ^ 2 := by
  have c : Commute z v := (Subgroup.mem_center_iff.mp hc v).symm
  rw [c.mul_pow, hz, one_mul]

/-- Präsentationsfreie Fassung: Das nächste Glied ist genau dann trivial,
wenn der Vertreter `y` Quadrat 1 hat und zentral ist. -/
theorem next_series_trivial_iff_center {G H : Type} [Group G] [Group H]
    (i : ℕ) (π : G →* H) (hπ : Function.Surjective π)
    (y z : G) (hz : z ^ 2 = 1) (hc : z ∈ Subgroup.center G)
    (hk : ∀ u : G, π u = 1 ↔ u = 1 ∨ u = z)
    (hl : ∀ v : H, v ∈ series H i ↔ v = 1 ∨ v = π y) :
    series G (i + 1) = ⊥ ↔ y ^ 2 = 1 ∧ y ∈ Subgroup.center G := by
  constructor
  · intro hbot
    obtain ⟨hsq, hcen⟩ := (series_succ_eq_bot_iff i).mp hbot
    -- Ein Element `u` des Glieds mit demselben Bild wie `y` wählen.
    have hy : π y ∈ series H i := (hl _).mpr (Or.inr rfl)
    rw [← series_map π hπ i] at hy
    obtain ⟨u, hu, huy⟩ := Subgroup.mem_map.mp hy
    rcases eq_or_eq_mul_of_map_eq π z hk huy.symm with h | h
    · rw [h]
      exact ⟨hsq u hu, hcen hu⟩
    · rw [h]
      exact ⟨(central_mul_sq hz hc u).trans (hsq u hu),
        (Subgroup.center G).mul_mem hc (hcen hu)⟩
  · rintro ⟨hy2, hyc⟩
    -- Jedes Element des Glieds ist eines von `1`, `z`, `y`, `z * y`.
    have key : ∀ u ∈ series G i, u ^ 2 = 1 ∧ u ∈ Subgroup.center G := by
      intro u hu
      have hπu : π u ∈ series H i := by
        rw [← series_map π hπ i]
        exact Subgroup.mem_map_of_mem π hu
      rcases (hl _).mp hπu with h1 | h1
      · rcases (hk u).mp h1 with h | h
        · rw [h]
          exact ⟨one_pow 2, (Subgroup.center G).one_mem⟩
        · rw [h]
          exact ⟨hz, hc⟩
      · rcases eq_or_eq_mul_of_map_eq π z hk h1 with h | h
        · rw [h]
          exact ⟨hy2, hyc⟩
        · rw [h]
          exact ⟨(central_mul_sq hz hc y).trans hy2,
            (Subgroup.center G).mul_mem hc hyc⟩
    exact (series_succ_eq_bot_iff i).mpr
      ⟨fun u hu => (key u hu).1, fun u hu => (key u hu).2⟩

/-- Endlicher Test: Das nächste Glied ist genau dann trivial, wenn `y`
Quadrat 1 hat und mit allen Erzeugern der Präsentation vertauscht. -/
theorem next_series_trivial_iff {G H : Type} [Group G] [Group H]
    {rs : Code} {xs : List G}
    (hp : Presents rs xs) (i : ℕ) (π : G →* H) (hπ : Function.Surjective π)
    (y z : G) (hz : z ^ 2 = 1) (hc : z ∈ Subgroup.center G)
    (hk : ∀ u : G, π u = 1 ↔ u = 1 ∨ u = z)
    (hl : ∀ v : H, v ∈ series H i ↔ v = 1 ∨ v = π y) :
    series G (i + 1) = ⊥ ↔ y ^ 2 = 1 ∧ ∀ x ∈ xs, x * y = y * x :=
  (next_series_trivial_iff_center i π hπ y z hz hc hk hl).trans
    (and_congr Iff.rfl (hp.mem_center_iff y))

end Gruppen2048.PC
