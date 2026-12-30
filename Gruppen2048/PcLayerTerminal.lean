module

public import Gruppen2048.PcBase32Ready

/-!
# Letztes Reihenglied bei mehreren Erzeugern der letzten Schicht

Ist `π : G →* H` ein zentraler Lift mit Kern `{1, z}` und wird das Glied
`series H k` durch die Bitwörter in den Bildern einer Liste `us` ausgeschöpft,
so ist `series G (k + 1)` genau dann trivial, wenn jeder Eintrag von `us`
Quadrat 1 hat und zentral ist. Die Einträge von `us` müssen dabei nur bis
auf den Faktor `z` in `series G k` liegen.
-/

@[expose] public section

namespace Gruppen2048.PC

/-! ### Zentrale Elemente mit Quadrat 1 -/

/-- Das Produkt zweier zentraler Elemente mit Quadrat 1 ist wieder zentral
und hat Quadrat 1. -/
theorem layer_central_sq_mul {G : Type} [Group G] {x u : G}
    (hx : x ^ 2 = 1 ∧ x ∈ Subgroup.center G)
    (hu : u ^ 2 = 1 ∧ u ∈ Subgroup.center G) :
    (x * u) ^ 2 = 1 ∧ x * u ∈ Subgroup.center G := by
  have hc : Commute x u := Subgroup.mem_center_iff.mp hu.2 x
  refine ⟨?_, (Subgroup.center G).mul_mem hx.2 hu.2⟩
  rw [hc.mul_pow, hx.1, hu.1, one_mul]

/-- Jedes Bitwort in zentralen Elementen mit Quadrat 1 ist zentral und hat
Quadrat 1. -/
theorem layer_word_central_sq {G : Type} [Group G] (us : List G)
    (h : ∀ x ∈ us, x ^ 2 = 1 ∧ x ∈ Subgroup.center G) (n : ℕ) :
    (word us n) ^ 2 = 1 ∧ word us n ∈ Subgroup.center G := by
  induction us generalizing n with
  | nil =>
    have h1 : word ([] : List G) n = 1 := by simp [word]
    rw [h1]
    exact ⟨one_pow 2, (Subgroup.center G).one_mem⟩
  | cons x xs ih =>
    have hx : x ^ 2 = 1 ∧ x ∈ Subgroup.center G := h x (by simp)
    have hw : (word xs (n >>> 1)) ^ 2 = 1 ∧
        word xs (n >>> 1) ∈ Subgroup.center G :=
      ih (fun x' hx' => h x' (List.mem_cons_of_mem _ hx')) (n >>> 1)
    simp only [word]
    split
    · exact layer_central_sq_mul hw hx
    · exact hw

/-! ### Bitwörter und Homomorphismen -/

/-- Homomorphismen vertauschen mit der Bildung von Bitwörtern. -/
theorem layer_word_map {G H : Type} [Group G] [Group H]
    (π : G →* H) (us : List G) (n : ℕ) :
    word (us.map π) n = π (word us n) := by
  induction us generalizing n with
  | nil => simp [word]
  | cons x xs ih =>
    simp only [List.map_cons, word]
    split
    · rw [map_mul, ih]
    · exact ih _

/-! ### Abstieg entlang eines zentralen Lifts -/

/-- Haben `x` und `u` dasselbe Bild und ist `u` zentral mit Quadrat 1, so
gilt dies auch für `x`. -/
theorem layer_central_sq_of_map_eq {G H : Type} [Group G] [Group H]
    (π : G →* H) {z : G} (hz : z ^ 2 = 1 ∧ z ∈ Subgroup.center G)
    (hk : ∀ u : G, π u = 1 ↔ u = 1 ∨ u = z)
    {x u : G} (hxu : π x = π u)
    (hu : u ^ 2 = 1 ∧ u ∈ Subgroup.center G) :
    x ^ 2 = 1 ∧ x ∈ Subgroup.center G := by
  rcases eq_or_eq_mul_of_map_eq π z hk hxu with h | h
  · rw [h]
    exact hu
  · rw [h]
    exact layer_central_sq_mul hz hu

/-! ### Hauptsatz -/

/-- Das nächste Glied der Reihe ist genau dann trivial, wenn alle Vertreter
der Erzeuger der letzten Schicht zentral sind und Quadrat 1 haben. -/
theorem next_series_trivial_list {G H : Type} [Group G] [Group H]
    (k : ℕ) (π : G →* H) (hπ : Function.Surjective π)
    (us : List G) (z : G) (hz : z ^ 2 = 1) (hc : z ∈ Subgroup.center G)
    (hk : ∀ u : G, π u = 1 ↔ u = 1 ∨ u = z)
    (hin : ∀ x ∈ us, π x ∈ series H k)
    (hall : ∀ v ∈ series H k, ∃ n : ℕ, v = word (us.map π) n) :
    series G (k + 1) = ⊥ ↔ ∀ x ∈ us, x ^ 2 = 1 ∧ x ∈ Subgroup.center G := by
  constructor
  · intro hbot x hx
    obtain ⟨hsq, hcen⟩ := (series_succ_eq_bot_iff k).mp hbot
    -- Ein Element `u` des Glieds mit demselben Bild wie `x` wählen.
    have hy : π x ∈ series H k := hin x hx
    rw [← series_map π hπ k] at hy
    obtain ⟨u, hu, hux⟩ := Subgroup.mem_map.mp hy
    exact layer_central_sq_of_map_eq π ⟨hz, hc⟩ hk hux.symm
      ⟨hsq u hu, hcen hu⟩
  · intro h
    -- Jedes Element des Glieds hat dasselbe Bild wie ein Bitwort in `us`.
    have key : ∀ u ∈ series G k, u ^ 2 = 1 ∧ u ∈ Subgroup.center G := by
      intro u hu
      have hπu : π u ∈ series H k := by
        rw [← series_map π hπ k]
        exact Subgroup.mem_map_of_mem π hu
      obtain ⟨n, hn⟩ := hall (π u) hπu
      have hn' : π u = π (word us n) := hn.trans (layer_word_map π us n)
      exact layer_central_sq_of_map_eq π ⟨hz, hc⟩ hk hn'
        (layer_word_central_sq us h n)
    exact (series_succ_eq_bot_iff k).mpr
      ⟨fun u hu => (key u hu).1, fun u hu => (key u hu).2⟩

/-- Endliche Fassung: Ist `G` durch `gs` präsentiert, so genügt es, die
Vertauschbarkeit mit den Erzeugern aus `gs` zu prüfen. -/
theorem next_series_trivial_list_of_presents {G H : Type} [Group G] [Group H]
    {rs : Code} {gs : List G} (hp : Presents rs gs)
    (k : ℕ) (π : G →* H) (hπ : Function.Surjective π)
    (us : List G) (z : G) (hz : z ^ 2 = 1) (hc : z ∈ Subgroup.center G)
    (hk : ∀ u : G, π u = 1 ↔ u = 1 ∨ u = z)
    (hin : ∀ x ∈ us, π x ∈ series H k)
    (hall : ∀ v ∈ series H k, ∃ n : ℕ, v = word (us.map π) n) :
    series G (k + 1) = ⊥ ↔
      ∀ x ∈ us, x ^ 2 = 1 ∧ ∀ g ∈ gs, g * x = x * g := by
  have hmain := next_series_trivial_list k π hπ us z hz hc hk hin hall
  constructor
  · intro hbot x hx
    have hx' := hmain.mp hbot x hx
    exact ⟨hx'.1, (Presents.mem_center_iff hp x).mp hx'.2⟩
  · intro h
    refine hmain.mpr fun x hx => ?_
    exact ⟨(h x hx).1, (Presents.mem_center_iff hp x).mpr (h x hx).2⟩

end Gruppen2048.PC
