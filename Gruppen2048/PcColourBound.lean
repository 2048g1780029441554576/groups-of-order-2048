module

public import Gruppen2048.PcLayerModel
public import Mathlib.Data.Nat.Notation

/-!
# Farbschranke für Listen paarweise verträglicher Elemente

Haben verschiedene Elemente einer duplikatfreien Liste `X` stets verschiedene
Farben, so ist `X` höchstens so lang wie die Farbliste. Wird die Schranke
angenommen, so tritt jede Farbe auf. Außerdem lassen sich aus einer Liste von
Paletten, die `X` alle treffen, simultan Vertreter in `X` auswählen.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Kernaussage der Farbschranke, ohne Bezug auf eine umgebende Kandidatenliste.
Der Beweis läuft per Induktion über `X`; im Schritt wird die Farbe des ersten
Elements einmal aus der Farbliste entfernt. -/
theorem colour_bound_of_mem (c : ℕ → ℕ) (X : List ℕ) :
    ∀ colours : List ℕ, X.Nodup → (∀ x ∈ X, c x ∈ colours) →
      (∀ x ∈ X, ∀ y ∈ X, c x = c y → x = y) →
      X.length ≤ colours.length ∧
      (colours.length ≤ X.length → ∀ i ∈ colours, ∃ x ∈ X, c x = i) := by
  induction X with
  | nil =>
    intro colours _ _ _
    refine ⟨Nat.zero_le _, ?_⟩
    intro h i hi
    cases colours with
    | nil => cases hi
    | cons b l => simp at h
  | cons a t ih =>
    intro colours hX hc hinj
    have ha : a ∉ t := (List.nodup_cons.mp hX).1
    have ht : t.Nodup := (List.nodup_cons.mp hX).2
    have hat : a ∈ a :: t := by simp
    have hca : c a ∈ colours := hc a hat
    have hlen : (colours.erase (c a)).length = colours.length - 1 :=
      List.length_erase_of_mem hca
    have hpos : 0 < colours.length := List.length_pos_of_mem hca
    -- Die Farben der übrigen Elemente überleben das Entfernen von `c a`.
    have hc' : ∀ x ∈ t, c x ∈ colours.erase (c a) := by
      intro x hx
      have hne : c x ≠ c a := by
        intro e
        have hxa : x = a := hinj x (List.mem_cons_of_mem a hx) a hat e
        rw [hxa] at hx
        exact ha hx
      exact (List.mem_erase_of_ne hne).mpr (hc x (List.mem_cons_of_mem a hx))
    have hinj' : ∀ x ∈ t, ∀ y ∈ t, c x = c y → x = y := by
      intro x hx y hy e
      exact hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) e
    have h := ih (colours.erase (c a)) ht hc' hinj'
    refine ⟨?_, ?_⟩
    · have h1 := h.1
      rw [hlen] at h1
      rw [List.length_cons]
      omega
    · intro hsat i hi
      rw [List.length_cons] at hsat
      by_cases hia : i = c a
      · exact ⟨a, hat, hia.symm⟩
      · have hle : (colours.erase (c a)).length ≤ t.length := by
          rw [hlen]
          omega
        obtain ⟨x, hx, hxi⟩ := h.2 hle i ((List.mem_erase_of_ne hia).mpr hi)
        exact ⟨x, List.mem_cons_of_mem a hx, hxi⟩

/-- Farbschranke: Die Elemente von `X` stammen aus der Kandidatenliste `vs`,
deren Farben sämtlich in `colours` liegen (eine endlich prüfbare Bedingung).
Ist `c` auf `X` injektiv, so hat `X` höchstens `colours.length` Elemente, und
bei Gleichheit tritt jede Farbe auf. -/
theorem colour_bound (X vs colours : List ℕ) (c : ℕ → ℕ)
    (hX : X.Nodup) (hs : ∀ x ∈ X, x ∈ vs) (he : ∀ x ∈ vs, c x ∈ colours)
    (hinj : ∀ x ∈ X, ∀ y ∈ X, c x = c y → x = y) :
    X.length ≤ colours.length ∧
    (colours.length ≤ X.length → ∀ i ∈ colours, ∃ x ∈ X, c x = i) :=
  colour_bound_of_mem c X colours hX (fun x hx => he x (hs x hx)) hinj

/-- Alle Auswahllisten, die aus jeder Palette genau einen Eintrag nehmen. -/
def paletteChoices : List (List ℕ) → List (List ℕ)
  | [] => [[]]
  | s :: ss => s.flatMap fun x => (paletteChoices ss).map (x :: ·)

/-- Trifft jede Palette die Liste `X`, so gibt es eine Auswahlliste, deren
Einträge sämtlich in `X` liegen. -/
theorem palette_select (X : List ℕ) (ps : List (List ℕ))
    (h : ∀ s ∈ ps, ∃ x ∈ s, x ∈ X) :
    ∃ ys ∈ paletteChoices ps, ∀ y ∈ ys, y ∈ X := by
  induction ps with
  | nil => exact ⟨[], by simp [paletteChoices], by simp⟩
  | cons s ss ih =>
    obtain ⟨x, hxs, hxX⟩ := h s (by simp)
    obtain ⟨ys, hys, hyX⟩ := ih (fun t ht => h t (List.mem_cons_of_mem s ht))
    refine ⟨x :: ys, ?_, ?_⟩
    · rw [paletteChoices]
      exact List.mem_flatMap.mpr ⟨x, hxs, List.mem_map.mpr ⟨ys, hys, rfl⟩⟩
    · intro y hy
      rcases List.mem_cons.mp hy with hyx | hy'
      · rw [hyx]
        exact hxX
      · exact hyX y hy'

end Gruppen2048.PC
