module

public import Gruppen2048.PcFlagLink

/-!
# Abschluss einer Verbindung in Vorwärtsrichtung

Ist `k` invers zu `f`, so lässt sich ein Weg zwischen den veränderten
Markierungen durch Nachschalten von `k` in einen Weg zwischen den
ursprünglichen Präsentationen übersetzen. Jeder Erzeuger des alten Weges wird
dabei durch ein positives Wort in den Zügen `ls` ersetzt. Ein letztes Wort
beseitigt die Verkettung von `g` mit `k`.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark.Flag

/-- Ein positives Wort von `z` nach `rapidCompose rs h k` verbindet die
Einsetzung von `z` mit der nacheinander ausgeführten Einsetzung von `h` und `k`. -/
theorem reach_of_follow_comp {H : Type} [Group H] {rs : Code} {xs : List H}
    {z h k : Images} {ls : Moves} (hb : Bounded rs) (hp : Presents rs xs)
    (hw : ∃ js, follow rs ls z js = rapidCompose rs h k) :
    Reach ls (substW xs z) (substW (substW xs h) k) := by
  obtain ⟨js, hj⟩ := hw
  have hr := reach_follow hb hp ls z js
  rw [hj, rapidCompose_eq hp hb, ← substW_comp hp.rels] at hr
  exact hr

/-- Nachschalten von `k` übersetzt Wege aus `hs` in Wege aus `ls`. Zugleich
bleibt man innerhalb der Präsentationen des Codes. -/
theorem reach_postcompose {H : Type} [Group H] {rs : Code} {us ws : List H}
    {k : Images} {hs ls : Moves} (hb : Bounded rs)
    (hh : ∀ h ∈ hs, Preserves rs h)
    (hstep : ∀ h ∈ hs, ∃ js, follow rs ls k js = rapidCompose rs h k)
    (hu : Presents rs us) (hd : Reach hs us ws) :
    Presents rs ws ∧ Reach ls (substW us k) (substW ws k) := by
  induction hd with
  | refl => exact ⟨hu, .refl⟩
  | step _ ha ih =>
    obtain ⟨hw, hr⟩ := ih
    exact ⟨hh _ ha hw, hr.trans (reach_of_follow_comp hb hw (hstep _ ha))⟩

/-- Rückführung ohne Bezug auf Markierungen: Ein Weg zwischen den Bildern
unter `f` und `g` liefert einen Weg zwischen den Ausgangslisten. -/
theorem reach_of_inverse {H : Type} [Group H] {rs : Code} {xs ys : List H}
    {f g k : Images} {hs ls : Moves} (hb : Bounded rs) (hf : Preserves rs f)
    (hh : ∀ h ∈ hs, Preserves rs h)
    (hinv : rapidCompose rs f k = ident rs.length)
    (hstep : ∀ h ∈ hs, ∃ js, follow rs ls k js = rapidCompose rs h k)
    (hend : ∃ js, follow rs ls (rapidCompose rs g k) js = ident rs.length)
    (hx : Presents rs xs) (hy : Presents rs ys)
    (hd : Reach hs (substW xs f) (substW ys g)) : Reach ls xs ys := by
  -- Der übersetzte Weg beginnt wegen der Inversen bereits bei `xs`
  have hpath := (reach_postcompose hb hh hstep (hf hx) hd).2
  rw [substW_comp hx.rels, ← rapidCompose_eq hx hb, hinv,
    substW_ident hx.rels] at hpath
  -- Das Schlusswort führt vom Ende des Weges nach `ys`
  obtain ⟨js, hj⟩ := hend
  have hlast := reach_follow hb hy ls (rapidCompose rs g k) js
  rw [hj, substW_ident hy.rels, rapidCompose_eq hy hb,
    ← substW_comp hy.rels] at hlast
  exact hpath.trans hlast

/-- Abschluss einer Verbindung in Vorwärtsrichtung. -/
theorem Link.finish {rs : Code} {vs ps : List ℕ} {f g k : Images} {hs ls : Moves}
    (hb : Bounded rs) (hf : Preserves rs f)
    (hh : ∀ h ∈ hs, Preserves rs h)
    (hinv : rapidCompose rs f k = ident rs.length)
    (hstep : ∀ h ∈ hs, ∃ js, follow rs ls k js = rapidCompose rs h k)
    (hend : ∃ js, follow rs ls (rapidCompose rs g k) js = ident rs.length) :
    Link rs vs ps f g hs ls false := by
  intro G H _ _ φ xs ys hx hy _ _ _ hd
  have hr : Reach ls xs ys :=
    reach_of_inverse hb hf hh hinv hstep hend hx hy hd
  simpa using hr

end Gruppen2048.PC.Mark.Flag
