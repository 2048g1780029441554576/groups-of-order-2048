module

public import Gruppen2048.PcLineOrbit

/-!
# Verschieben letzter Schichten entlang bekannter Wirkungen

Eine geprüfte Zeile liefert ihren Code für jede Erweiterung, deren
Projektion bezüglich irgendeiner Erzeugerliste der Elterngruppe alle
Faktoren der Zeile besitzt. Die Erzeugerliste darf dabei gewechselt
werden: Bekannte Wirkungen auf die eindimensionalen Faktoren
transportieren die unterstützten Maskenmengen.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Besitzt eine Erweiterung von `H` bezüglich einer beliebigen Erzeugerliste
`ys` alle Faktoren der Zeile, so hat sie den Code dieser Zeile. -/
theorem LayerRow.cover_of_lines {p : List ℕ} {t : Code → ℕ → Bool} {rs ss : Code}
    {k : ℕ} {bs : List ℕ} {G H : Type} [Group G] [Group H] [Finite G] {xs ys : List H}
    (h : LayerRow t k rs bs ss) (hp : Presents rs xs) (hh : HasShape H p)
    (hpos : 0 < p.length) (hr : Ready p t rs) (hg : HasShape G (p ++ [k]))
    (hy : Presents rs ys) {φ : G →* H} (hs : Function.Surjective φ)
    (hl : ∀ a ∈ (combos bs).tail, HasLine φ rs ys a) : HasCode G ss := by
  -- Das Modell der Zeile und seine Projektion auf die Elterngruppe.
  obtain ⟨K, _, hK, hc⟩ := h.sound hp hh hpos hr
  have : Finite K := by
    obtain ⟨_, hz⟩ := hc
    exact hz.finite
  obtain ⟨χ, hχ, hkχ, hline⟩ := h.factors hp hh hpos hr hc
  -- Jeder Faktor des Modells ist nach Voraussetzung auch ein Faktor von `G`.
  have hiso : Nonempty (G ≃* K) :=
    hK.layer_unmarked_of_inclusion hg hh hpos χ hχ hkχ φ hs hp hr hy
      fun a ha ht hla => hl a ((hline a ha ht).mp hla)
  obtain ⟨e⟩ := hiso
  exact hc.iso e.symm

/-- Bezüglich einer geeigneten Erzeugerliste der Elterngruppe besitzt `φ`
alle Faktoren aus `ls`. -/
def SupportsLines {G H : Type} [Group G] [Group H] (φ : G →* H) (rs : Code)
    (ls : List ℕ) : Prop :=
  ∃ ys : List H, Presents rs ys ∧ ∀ a ∈ ls, HasLine φ rs ys a

/-- Eine Teilmenge unterstützter Masken wird ebenfalls unterstützt. -/
theorem SupportsLines.mono {G H : Type} [Group G] [Group H] {φ : G →* H} {rs : Code}
    {ls ms : List ℕ} (h : SupportsLines φ rs ls) (hs : ∀ a ∈ ms, a ∈ ls) :
    SupportsLines φ rs ms := by
  obtain ⟨ys, hy, hl⟩ := h
  exact ⟨ys, hy, fun a ha => hl a (hs a ha)⟩

open Mark in
/-- Ein geprüfter Wechsel der Elternerzeuger transportiert die unterstützten
Masken entlang seiner bekannten Wirkung. -/
theorem SupportsLines.step {G H : Type} [Group G] [Group H] {φ : G →* H} {rs : Code}
    {ls ms : List ℕ} {g pre : Mark.Images} {a : List (ℕ × ℕ)}
    (h : SupportsLines φ rs ls) (hb : Bounded rs) (hg : Mark.quickMap rs rs g pre = true)
    (ha : Mark.LineAction rs g a) (hc : Mark.carries a ls ms = true) :
    SupportsLines φ rs ms := by
  obtain ⟨ys, hy, hl⟩ := h
  -- Die Bilder der Erzeuger bilden wieder eine Erzeugerliste zum Code `rs`.
  obtain ⟨him, hcov⟩ := quickMap_sound (show Realizes rs from ⟨H, _, ys, hy⟩) hb hg
  refine ⟨substW ys g, presents_substW hy rfl him hcov, ?_⟩
  intro b hbm
  -- Jede neue Maske ist das Bild einer bereits unterstützten Maske.
  unfold Mark.carries at hc
  have h1 := List.all_eq_true.mp hc b hbm
  obtain ⟨q, hq, hqb⟩ := List.any_eq_true.mp h1
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hqb
  obtain ⟨hdst, hsrc⟩ := hqb
  rw [← hdst]
  exact ha hb q hq (hl q.1 hsrc)

/-- Unterstützt die Projektion alle nichtleeren Teilsummen der Maskenbasis,
so besitzt die Erweiterung den Code der Zeile. -/
theorem LayerRow.cover_of_supports {p : List ℕ} {t : Code → ℕ → Bool} {rs ss : Code}
    {k : ℕ} {bs : List ℕ} {G H : Type} [Group G] [Group H] [Finite G] {xs : List H}
    (h : LayerRow t k rs bs ss) (hp : Presents rs xs) (hh : HasShape H p)
    (hpos : 0 < p.length) (hr : Ready p t rs) (hg : HasShape G (p ++ [k]))
    {φ : G →* H} (hs : Function.Surjective φ)
    (hl : SupportsLines φ rs (combos bs).tail) : HasCode G ss := by
  obtain ⟨ys, hy, hly⟩ := hl
  exact h.cover_of_lines hp hh hpos hr hg hy hs hly

/-- Führt ein geprüfter Erzeugerwechsel die unterstützten Masken in die
Teilsummen einer Zeile über, so besitzt die Erweiterung deren Code. -/
theorem LayerRow.cover_of_step {p : List ℕ} {t : Code → ℕ → Bool} {rs ss : Code}
    {k : ℕ} {bs ls : List ℕ} {G H : Type} [Group G] [Group H] [Finite G] {xs : List H}
    {g pre : Mark.Images} {a : List (ℕ × ℕ)}
    (h : LayerRow t k rs bs ss) (hp : Presents rs xs) (hh : HasShape H p)
    (hpos : 0 < p.length) (hr : Ready p t rs) (hg : HasShape G (p ++ [k]))
    {φ : G →* H} (hs : Function.Surjective φ) (hl : SupportsLines φ rs ls)
    (hq : Mark.quickMap rs rs g pre = true) (ha : Mark.LineAction rs g a)
    (hc : Mark.carries a ls (combos bs).tail = true) : HasCode G ss :=
  h.cover_of_supports hp hh hpos hr hg hs (hl.step hr.1 hq ha hc)

end Gruppen2048.PC
