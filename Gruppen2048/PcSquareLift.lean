module

public import Gruppen2048.PcSquareLinear
public import Gruppen2048.PcLayerMarkProject
public import Gruppen2048.PcLayerSquares

/-!
# Quadrate von Urbildern unter der Projektion auf den Quotienten

Die letzten `k` Erzeuger einer Präsentation von `G` seien zentral vom
Exponenten zwei und liegen im Kern von `π : G →* H`. Die Bilder der ersten `d`
Erzeuger sollen `H` präsentieren. Dann hängt das Quadrat eines Elements von `G`
nur von seinem Bild in `H` ab und lässt sich am Normalwort des Bildes ablesen.

Der Satz liegt wie die übrigen Schnittstellen im Namensraum `Gruppen2048.PC`.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Stellt das Bitwort `i` unterhalb von `2 ^ d` das Bild von `x` im Quotienten
dar, so hat das mit `i` gebildete Wort in `G` dasselbe Quadrat wie `x`. -/
theorem lift_square_eq {G H : Type} [Group G] [Group H] {e rs : Code} {d k : ℕ}
    {xs : List G} (π : G →* H) (hx : Presents rs xs) (hb : Bounded rs)
    (hl : rs.length = d + k) (ht : (List.range' d k).all (terminal rs) = true)
    (he : e.length = d) (hp : Presents e ((xs.take d).map π))
    (hdrop : (xs.drop d).map π = List.replicate k 1)
    {i : ℕ} (hi : i < 2 ^ d) {x : G} (heq : word ((xs.take d).map π) i = π x) :
    word xs i ^ 2 = x ^ 2 := by
  -- Das Element `x` wird als Normalwort mit Nummer `a` geschrieben
  obtain ⟨a, _, rfl⟩ := Mark.wordExists hx x
  have hlen : xs.length = d + k := hx.rels.length.trans hl
  have hd : d ≤ xs.length := by omega
  have htake : ((xs.take d).map π).length = d := by
    rw [List.length_map, List.length_take_of_le hd]
  -- Die Bilder aller Erzeuger zerfallen in die Marke von `H` und Einsen
  have hsplit : xs.map π = (xs.take d).map π ++ List.replicate k 1 := by
    rw [← hdrop, ← List.map_append, List.take_append_drop]
  -- Die Projektion kürzt das Bitwort auf die ersten `d` Stellen
  have hproj : π (word xs a) = word ((xs.take d).map π) (a % 2 ^ d) := by
    rw [← word_map π xs a, hsplit, word_append_replicate_one, htake]
  -- Die Eindeutigkeit der Normalwörter in `H` bestimmt die unteren Bits
  have hia : i = a % 2 ^ d := by
    apply Mark.wordInjective hp
    · rw [he]
      exact hi
    · rw [he]
      exact Nat.mod_lt _ (Nat.two_pow_pos d)
    · exact heq.trans hproj
  -- Das Quadrat hängt nur von den unteren `d` Bits ab
  rw [hx.square_periodic hb hl ht a, hia]

end Gruppen2048.PC
