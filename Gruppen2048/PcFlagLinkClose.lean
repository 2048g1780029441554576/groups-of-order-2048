module

public import Gruppen2048.PcFlagLinkFinish

/-!
# Abschluss einer Verbindung durch eine einzige Prüfung

Die Voraussetzungen von `Link.finish` werden zu einer berechenbaren Prüfung
zusammengefasst. Die Liste `ws` enthält zu jedem Zug aus `hs` ein positives
Wort in den Zügen `ls`. Das Wort `last` beseitigt am Ende die Verkettung von
`g` mit `k`.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark.Flag

/-- Gemeinsame Prüfung aller Bedingungen für den Abschluss einer Verbindung. -/
def finishCheck (rs : Code) (f g k : Images) (hs ls : Moves)
    (ws : List (List ℕ)) (last : List ℕ) : Bool :=
  quickMap rs rs f k && (rapidCompose rs f k == ident rs.length) &&
    (ws.length == hs.length) && (hs.zip ws).all (fun p =>
      follow rs ls k p.2 == rapidCompose rs p.1 k) &&
    (follow rs ls (rapidCompose rs g k) last == ident rs.length)

/-- Gilt eine Beziehung für alle Paare zweier gleich langer Listen, so besitzt
jedes Element der ersten Liste einen Partner. -/
private theorem exists_partner_of_zip {α β : Type} {P : α → β → Prop}
    {xs : List α} {ys : List β} (hl : ys.length = xs.length)
    (hz : ∀ p ∈ xs.zip ys, P p.1 p.2) : ∀ a ∈ xs, ∃ b, P a b := by
  induction xs generalizing ys with
  | nil =>
    intro a ha
    simp at ha
  | cons x xs ih =>
    intro a ha
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      rcases List.mem_cons.mp ha with hax | hat
      · rw [hax]
        exact ⟨y, hz (x, y) (by simp)⟩
      · refine ih (ys := ys) (by simpa using hl) (fun p hp => hz p ?_) a hat
        rw [List.zip_cons_cons]
        exact List.mem_cons_of_mem _ hp

/-- Die bestandene Prüfung liefert alle Voraussetzungen von `Link.finish`,
die nicht die Züge aus `hs` selbst betreffen. -/
theorem finishCheck_sound {rs : Code} {f g k : Images} {hs ls : Moves}
    {ws : List (List ℕ)} {last : List ℕ} (hb : Bounded rs)
    (hc : finishCheck rs f g k hs ls ws last = true) :
    Preserves rs f ∧ rapidCompose rs f k = ident rs.length ∧
      (∀ h ∈ hs, ∃ js, follow rs ls k js = rapidCompose rs h k) ∧
      ∃ js, follow rs ls (rapidCompose rs g k) js = ident rs.length := by
  unfold finishCheck at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hq, hinv⟩, hlen⟩, hws⟩, hend⟩ := hc
  -- Jeder Zug aus `hs` erhält sein Wort aus der Liste `ws`
  have hstep : ∀ h ∈ hs, ∃ js, follow rs ls k js = rapidCompose rs h k :=
    exists_partner_of_zip
      (P := fun (h : Images) (js : List ℕ) =>
        follow rs ls k js = rapidCompose rs h k)
      (eq_of_beq hlen)
      (fun p hp => eq_of_beq (List.all_eq_true.mp hws p hp))
  exact ⟨preserves_of_quick hb hq, eq_of_beq hinv, hstep, ⟨last, eq_of_beq hend⟩⟩

/-- Abschluss einer Verbindung in Vorwärtsrichtung durch eine einzige Prüfung. -/
theorem Link.close {rs : Code} {vs ps : List ℕ} {f g k : Images} {hs ls : Moves}
    {ws : List (List ℕ)} {last : List ℕ} (hb : Bounded rs)
    (hh : ∀ h ∈ hs, Preserves rs h)
    (hc : finishCheck rs f g k hs ls ws last = true) :
    Link rs vs ps f g hs ls false := by
  obtain ⟨hf, hinv, hstep, hend⟩ := finishCheck_sound hb hc
  exact Link.finish hb hf hh hinv hstep hend

end Gruppen2048.PC.Mark.Flag
