module

public import Gruppen2048.PcRapidEdges
public import Gruppen2048.PcLayerStabilizer

/-!
# Beschleunigte Prüfung einer Schicht der Bahntabelle

Die Prüfung einer Schicht setzt Bilder zusammen, einmal beim Ausschluss
fremder Bahnpunkte und einmal beim Vergleich der Kanten. Beide Stellen
verwenden hier die schnelle Verknüpfung. Für beschränkte und realisierte
Präsentationen stimmt das Ergebnis mit der ursprünglichen Prüfung überein,
sodass alle Folgerungen aus `Orbit.layerCheck` verfügbar bleiben.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark

/-- Ausschluss eines anderen Bahnpunktes mit schneller Verknüpfung. -/
def Point.rapidEscape (rs ss : Code) (k : ℕ) (vs bs : List ℕ) (s : Point) : Bool :=
  s.img == ident rs.length ||
  (vs.contains s.tag && !((combos bs).tail.contains s.tag) &&
    s.pre.all (fun a => decide (a < 2 ^ (rs.length + 1))) &&
    checks (Quick.fast (liftCode rs s.tag)) ss s.pre &&
    (rapidCompose rs s.img s.pre == ident rs.length ++ List.replicate k 0))

/-- Prüfung einer Schicht mit schnellem Ausschluss und schnellen Kanten. -/
def Orbit.rapidLayer (o : Orbit) (rs ss : Code) (k : ℕ) (gs : Moves)
    (vs bs : List ℕ) : Bool :=
  o.points.any (fun s => s.img == ident rs.length) &&
  o.table.all (fun r => r.1.rapidEscape rs ss k vs bs && o.rapidEdges rs r.1 gs r.2)

variable {G : Type} [Group G] {rs ss : Code} {xs : List G} {k : ℕ}
  {o : Orbit} {gs : Moves} {vs bs : List ℕ}

/-- Der schnelle Ausschluss stimmt mit dem ursprünglichen überein. -/
theorem Point.rapidEscape_eq (hp : Presents rs xs) (hb : Bounded rs)
    (ss : Code) (k : ℕ) (vs bs : List ℕ) (s : Point) :
    s.rapidEscape rs ss k vs bs = s.escape rs ss k vs bs := by
  rw [Point.rapidEscape, Point.escape, rapidCompose_eq hp hb]

/-- Die schnelle Schichtprüfung stimmt mit der ursprünglichen überein. -/
theorem Orbit.rapidLayer_eq (hp : Presents rs xs) (hb : Bounded rs)
    (o : Orbit) (ss : Code) (k : ℕ) (gs : Moves) (vs bs : List ℕ) :
    o.rapidLayer rs ss k gs vs bs = o.layerCheck rs ss k gs vs bs := by
  -- Zunächst werden die Prüfungen einer einzelnen Tabellenzeile verglichen.
  have he : (fun r : Point × List Edge =>
      r.1.rapidEscape rs ss k vs bs && o.rapidEdges rs r.1 gs r.2) =
      (fun r : Point × List Edge =>
        r.1.escape rs ss k vs bs && o.edges rs r.1 gs r.2) := by
    funext r
    rw [Point.rapidEscape_eq hp hb ss k vs bs r.1,
      Orbit.rapidEdges_eq hp hb o r.1 gs r.2]
  rw [Orbit.rapidLayer, Orbit.layerCheck, he]

/-- Eine erfolgreiche schnelle Schichtprüfung beweist die ursprüngliche. -/
theorem Orbit.rapidLayer_sound (hr : Realizes rs) (hb : Bounded rs)
    (hc : o.rapidLayer rs ss k gs vs bs = true) :
    o.layerCheck rs ss k gs vs bs = true := by
  obtain ⟨H,_,ys,hp⟩ := hr
  exact (Orbit.rapidLayer_eq hp hb o ss k gs vs bs).symm.trans hc

end Gruppen2048.PC.Mark
