module

public import Gruppen2048.PcMarkQuick

/-!
# Spuren von Zügen und Pivotbilder

Eine Liste von Zugnummern wird von links nach rechts zu einer einzigen
Bilderliste verkettet. Die zugehörige Substitution ist durch die Züge
erreichbar. Beginnt die Bilderliste mit den ersten `i` Erzeugern und einem
passenden Pivotwort, so stimmt die neue Erzeugerliste an den ersten `i + 1`
Stellen mit der Zielliste überein.
-/

@[expose] public section

namespace Gruppen2048.PcPivotTrace

open Gruppen2048.PC Gruppen2048.PC.Mark

/-- Ein Schritt der Spur: Verkettung mit dem Zug der Nummer `s`.
Ungültige Nummern werden übersprungen. -/
def pivotStep (rs : Code) (gs : Moves) (a : Images) (s : ℕ) : Images :=
  match gs[s]? with
  | some m => compose rs a m
  | none => a

/-- Verkettung aller Züge der Spur, beginnend mit der identischen
Substitution. -/
def pivotWord (rs : Code) (gs : Moves) (steps : List ℕ) : Images :=
  steps.foldl (pivotStep rs gs) (ident rs.length)

/-! ### Erreichbarkeit entlang einer Spur -/

/-- Ein einzelner Schritt der Spur erhält die Erreichbarkeit. -/
theorem reach_pivotStep {G : Type} [Group G] {rs : Code} {xs : List G}
    (hr : Relations rs xs) {gs : Moves} {a : Images}
    (h : Reach gs xs (substW xs a)) (s : ℕ) :
    Reach gs xs (substW xs (pivotStep rs gs a s)) := by
  cases hs : gs[s]? with
  | none =>
    have he : pivotStep rs gs a s = a := by
      simp only [pivotStep, hs]
    rw [he]
    exact h
  | some m =>
    have he : pivotStep rs gs a s = compose rs a m := by
      simp only [pivotStep, hs]
    rw [he, ← substW_comp hr]
    exact Reach.step h (List.mem_of_getElem? hs)

/-- Eine ganze Spur erhält die Erreichbarkeit, unabhängig vom Startwert. -/
theorem reach_foldl {G : Type} [Group G] {rs : Code} {xs : List G}
    (hr : Relations rs xs) {gs : Moves} (steps : List ℕ) (a : Images)
    (h : Reach gs xs (substW xs a)) :
    Reach gs xs (substW xs (steps.foldl (pivotStep rs gs) a)) := by
  induction steps generalizing a with
  | nil => exact h
  | cons s steps ih =>
    rw [List.foldl_cons]
    exact ih _ (reach_pivotStep hr h s)

/-- Die durch eine Spur berechnete Substitution ist durch Züge erreichbar. -/
theorem pivotReach {G : Type} [Group G] {rs : Code} {xs : List G}
    (hp : Presents rs xs) (gs : Moves) (steps : List ℕ) :
    Reach gs xs (substW xs (pivotWord rs gs steps)) := by
  have h0 : Reach gs xs (substW xs (ident rs.length)) := by
    rw [substW_ident hp.rels]
    exact Reach.refl
  exact reach_foldl hp.rels steps (ident rs.length) h0

/-! ### Anfangsstücke der identischen Substitution -/

/-- Länge der identischen Bilderliste. -/
theorem length_ident (n : ℕ) : (ident n).length = n := by
  simp [ident]

/-- Die identische Bilderliste wächst jeweils um eine Zweierpotenz. -/
theorem ident_succ (n : ℕ) : ident (n + 1) = ident n ++ [2 ^ n] := by
  simp [ident, List.range_succ]

/-- Anfangsstücke der identischen Bilderliste sind wieder identische
Bilderlisten. -/
theorem ident_take {n j : ℕ} (hj : j ≤ n) : (ident n).take j = ident j := by
  induction n with
  | zero =>
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    rfl
  | succ n ih =>
    rcases Nat.lt_or_ge n j with h | h
    · obtain rfl : j = n + 1 := by omega
      exact List.take_of_length_le (Nat.le_of_eq (length_ident (n + 1)))
    · have hl : j ≤ (ident n).length := by
        rw [length_ident]
        exact h
      rw [ident_succ n, List.take_append_of_le_length hl]
      exact ih h

/-! ### Anfangsstücke eingesetzter Listen -/

/-- Einsetzen ist mit Anfangsstücken verträglich. -/
theorem substW_take {G : Type} [Group G] (xs : List G) (a : Images) (j : ℕ) :
    (substW xs a).take j = substW xs (a.take j) := by
  simp only [substW, List.map_take]

/-- Einsetzen in eine um ein Wort verlängerte Bilderliste. -/
theorem substW_snoc {G : Type} [Group G] (xs : List G) (a : Images) (v : ℕ) :
    substW xs (a ++ [v]) = substW xs a ++ [word xs v] := by
  simp [substW]

/-- Die kurze identische Bilderliste liefert das Anfangsstück der
Erzeugerliste. -/
theorem substW_ident_take {G : Type} [Group G] {rs : Code} {xs : List G}
    (hr : Relations rs xs) {j : ℕ} (hj : j ≤ rs.length) :
    substW xs (ident j) = xs.take j := by
  rw [← ident_take hj, ← substW_take, substW_ident hr]

/-- Stimmen zwei Erzeugerlisten an den ersten `i` Stellen überein und trifft
das Pivotwort den nächsten Erzeuger, so stimmen die Listen nach der
Substitution an den ersten `i + 1` Stellen überein. -/
theorem pivotAgreement {G : Type} [Group G] {rs : Code} {xs ys : List G}
    {i v : ℕ} {a : Images} (hx : Presents rs xs) (hy : Presents rs ys)
    (hi : i < rs.length) (he : xs.take i = ys.take i)
    (hw : word xs v = word ys (2^i)) (ha : a.take (i+1) = ident i ++ [v]) :
    (substW xs a).take (i+1) = ys.take (i+1) := by
  have hle : i ≤ rs.length := Nat.le_of_lt hi
  calc
    (substW xs a).take (i+1) = substW xs (a.take (i+1)) :=
      substW_take xs a (i+1)
    _ = substW xs (ident i ++ [v]) := by rw [ha]
    _ = xs.take i ++ [word xs v] := by
      rw [substW_snoc, substW_ident_take hx.rels hle]
    _ = ys.take i ++ [word ys (2^i)] := by rw [he, hw]
    _ = substW ys (ident (i+1)) := by
      rw [ident_succ, substW_snoc, substW_ident_take hy.rels hle]
    _ = ys.take (i+1) := substW_ident_take hy.rels (Nat.succ_le_of_lt hi)

end Gruppen2048.PcPivotTrace

namespace Gruppen2048.PC.Mark

-- Die Schnittstelle steht auch im gemeinsamen Namensraum zur Verfügung.
export Gruppen2048.PcPivotTrace (pivotWord pivotReach pivotAgreement)

end Gruppen2048.PC.Mark
