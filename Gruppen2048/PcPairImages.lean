module

public import Gruppen2048.PcPairMove

/-!
# Paarmodelle aus Bildlisten

Ist bereits bekannt, dass die substituierten Erzeuger die Elterngruppe
präsentieren, so muss für die geliftete Gruppe keine Überdeckung mehr geprüft
werden. Es genügt, dass die Bilder die Relationen der Zielmaske erfüllen. Die
Bijektivität der Normalform folgt aus der Elterngruppe und dem zweielementigen
Kern der Projektion.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark

/-- Über einer Präsentation der Elterngruppe genügen die Relationen der
gelifteten Maske bereits für eine Präsentation der Erweiterung. -/
theorem presents_of_lifted_relations {A H : Type} [Group A] [Group H] {rs : Code}
    {vs : List A} {z : A} {b : ℕ} (π : A →* H)
    (hr : Relations (liftCode rs b) (vs ++ [z])) (hq : Presents rs (vs.map π))
    (hz : z ≠ 1) (hk : ∀ x, π x = 1 ↔ x = 1 ∨ x = z) :
    Presents (liftCode rs b) (vs ++ [z]) :=
  ⟨hr, Extension.lift_bijective π z hk hz hq (liftCode_ok rs b)⟩

/-- Bei der Substitution zählt jeder Eintrag nur modulo der Codeordnung. -/
theorem substW_images_mod {H : Type} [Group H] {rs : Code} {xs : List H}
    (hl : xs.length = rs.length) (img : Images) :
    substW xs (img.map (· % 2 ^ rs.length)) = substW xs img := by
  unfold substW
  rw [List.map_map]
  apply List.map_congr_left
  intro n _
  change word xs (n % 2 ^ rs.length) = word xs n
  rw [← hl]
  simp only [word_mod]

/-- Präsentieren die substituierten Erzeuger die Elterngruppe und erfüllen die
gelifteten Bilder die Relationen der Zielmaske, so gibt es ein gemeinsames
Modell für beide Masken. Eine Überdeckung muss nicht geprüft werden. -/
theorem pairModel_of_images {H : Type} [Group H] {rs : Code} {xs : List H} {g img : Images}
    {a b : ℕ}
    (hp : Presents rs xs) (hq : Presents rs (substW xs g)) (hb : Bounded rs)
    (hn : a ∈ normalBits rs) (hg : img.map (· % 2 ^ rs.length) = g)
    (hi : isMap (liftCode rs b) (liftCode rs a) (fixLast rs img) = true) :
    PairModel rs xs (substW xs g) a b := by
  -- Die normale Ausgangsmaske wird durch eine Gruppe realisiert
  obtain ⟨A, iA, us, hu⟩ := normal_sound hb hn
  obtain ⟨ws, z, hw⟩ := split_lift (G := A) (rs := rs) (b := a) ⟨us, hu⟩
  -- Die kanonische Projektion auf die Elterngruppe hat den Kern `{1, z}`
  obtain ⟨π, _, hwm, hne, _, hker⟩ := hp.project hw hb (liftCode_ok rs a)
  have hz : π z = 1 := (hker z).mpr (Or.inr rfl)
  -- Die gelifteten Bilder liegen über den substituierten Erzeugern
  have hvm : (substW (ws ++ [z]) img).map π = substW xs g := by
    rw [substW_drop π hz, hwm, ← hg]
    exact (substW_images_mod hp.rels.length img).symm
  -- Die Relationen der Zielmaske stammen aus der geprüften Abbildung
  have hr : Relations (liftCode rs b) (substW (ws ++ [z]) img ++ [z]) := by
    rw [← fixLast_eq hw]
    exact hw.rels.of_isMap hi
  -- Die Bijektivität folgt aus der Präsentation der Elterngruppe
  have hq' : Presents rs ((substW (ws ++ [z]) img).map π) := by
    rw [hvm]
    exact hq
  have hd : Presents (liftCode rs b) (substW (ws ++ [z]) img ++ [z]) :=
    presents_of_lifted_relations π hr hq' hne hker
  exact ⟨A, iA, π, ws, substW (ws ++ [z]) img, z, hw, hwm, hz, hd, hvm⟩

/-- Besitzt jede Zeile einer Tabelle eine passende Bildliste, so beschreibt die
Tabelle die Wirkung der Substitution auf den markierten Faktoren. Die
Präsentation der Elterngruppe wird dabei nur einmal benötigt. -/
theorem lineAction_of_images {H : Type} [Group H] {rs : Code} {xs : List H} {g : Images}
    {ps : List (ℕ × ℕ)}
    (hp : Presents rs xs) (hq : Presents rs (substW xs g)) (hb : Bounded rs)
    (h : ∀ q ∈ ps, q.1 ∈ normalBits rs ∧ ∃ img : Images,
      img.map (· % 2 ^ rs.length) = g ∧
        isMap (liftCode rs q.2) (liftCode rs q.1) (fixLast rs img) = true) :
    LineAction rs g ps := by
  refine lineAction_of_pairModels hp ?_
  intro q hqs
  obtain ⟨hn, img, hg, hi⟩ := h q hqs
  exact pairModel_of_images hp hq hb hn hg hi

end Gruppen2048.PC.Mark
