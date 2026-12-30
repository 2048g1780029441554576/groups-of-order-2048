module

public import Gruppen2048.PcLabelMatches

/-!
# Korrektheit der Zuordnung von Marken zu Kindcodes

Jede Marke eines Blocks trifft mindestens einen Code einer vollständigen
Kinderliste. Umgekehrt überträgt sich das gegenseitige Ausschließen zweier
Marken auf die zugeordneten Codes, weil ein Code die Gruppe bis auf
Isomorphie festlegt und Maskenbasen unter Isomorphie invariant sind.

Hinweis: `DistinctAt` muss über `PcLabelMatches` transitiv sichtbar sein.
Andernfalls ist das Modul mit dieser Definition zusätzlich zu importieren.
-/

@[expose] public section

namespace Gruppen2048.PC

variable {p : List ℕ} {k : ℕ} {rs : Code} {cs : List Code} {bs : List (List ℕ)}

/-- Eine Gruppe mit vorgegebenem Profil ist endlich, denn ihre Ordnung ist
eine Zweierpotenz und damit nicht null. -/
private theorem finite_of_shape_aux {G : Type} [Group G] {q : List ℕ}
    (hg : HasShape G q) : Finite G := by
  have h := hg 0
  rw [series_zero, Subgroup.card_top] at h
  exact Nat.finite_of_card_ne_zero (by rw [h]; exact pow_ne_zero _ (by decide))

/-- Passt eine Marke zu einem Code, so trägt jede Gruppe mit diesem Code
auch die Marke. -/
private theorem basis_of_match_aux {a : BasisLabel} {s : Code} {L : Type} [Group L]
    (hm : LabelMatches p k a s) (hc : HasCode L s) : HasBasis p k L a := by
  obtain ⟨G, iG, _, hb, hs⟩ := hm
  obtain ⟨e⟩ := HasCode.equiv hs hc
  exact HasBasis.iso hb e

/-- Schließen sich zwei Marken aus, so kann keine Gruppe des verlängerten
Profils zugleich die beiden zugeordneten Codes realisieren. -/
private theorem distinct_of_apart_aux {a a' : BasisLabel} {b b' : Code}
    (h : LabelApart p k a a') (u : LabelMatches p k a b)
    (v : LabelMatches p k a' b') : DistinctAt (p ++ [k]) b b' := by
  intro L _ _ hL hb hb'
  exact h hL (basis_of_match_aux u hb) (basis_of_match_aux v hb')

/-- Ist die Codeliste für alle Kinder des Elterncodes vollständig, so passt
jede Marke des Blocks zu mindestens einem Code der Liste. -/
theorem BasisBlock.match_total (hb : BasisBlock p k rs bs)
    (hc : ∀ {G : Type} [Group G] [Finite G], HasShape G (p ++ [k]) →
      HasCode (G ⧸ series G p.length) rs → ∃ ss ∈ cs, HasCode G ss) :
    ∀ a ∈ labels rs bs, ∃ s ∈ cs, LabelMatches p k a s := by
  intro a ha
  obtain ⟨b, hbm, rfl⟩ := mem_labels_iff.mp ha
  -- Der Block liefert eine Gruppe, welche die Marke realisiert.
  obtain ⟨G, iG, hg, hG⟩ := hb.sound b hbm
  haveI : Finite G := finite_of_shape_aux hg
  -- Ihr Quotient trägt den Elterncode, also greift die Vollständigkeit.
  obtain ⟨s, hs, hcs⟩ := hc hg (HasBasis.parent hG hg)
  exact ⟨s, hs, G, iG, hg, hG, hcs⟩

/-- Ein zugeordneter Code wird realisiert und ist daher nicht von sich
selbst verschieden. -/
theorem LabelMatches.diagonal (a : BasisLabel) (b : Code) (h : LabelMatches p k a b) :
    ¬ DistinctAt (p ++ [k]) b b := by
  intro hd
  obtain ⟨G, iG, hg, _, hc⟩ := h
  haveI : Finite G := finite_of_shape_aux hg
  exact hd hg hc hc

/-- Codes zu einander ausschließenden Marken sind in beiden Richtungen
verschieden. -/
theorem LabelMatches.separate (a a' : BasisLabel) (b b' : Code) (h : LabelApart p k a a')
    (u : LabelMatches p k a b) (v : LabelMatches p k a' b') :
    DistinctAt (p ++ [k]) b b' ∧ DistinctAt (p ++ [k]) b' b := by
  refine ⟨distinct_of_apart_aux h u v, ?_⟩
  -- Die zweite Richtung folgt durch Vertauschen der beiden Realisierungen.
  intro L _ _ hL hb' hb
  exact h hL (basis_of_match_aux u hb) (basis_of_match_aux v hb')

end Gruppen2048.PC
