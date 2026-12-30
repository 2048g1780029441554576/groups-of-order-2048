module

public import Gruppen2048.PcRapidCompose
public import Gruppen2048.PcMarkOrbit

/-!
# Schnelle Prüfung der Kanten eines Bahnzertifikats

Die Kantenprüfung aus `PcMarkOrbit` wertet Wege mit `compose` aus. Hier wird
jede Verkettung durch `rapidCompose` ersetzt. Für beschränkte Codes, die eine
Gruppe präsentieren, stimmen beide Prüfungen überein, sodass sich alle
Korrektheitsaussagen über `Orbit.edges` unverändert übertragen.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark

/-- Schnelle Auswertung eines Weges vom Ziel her, vgl. `path`. -/
def rapidPath (rs : Code) (cs : List Change) : List ℕ → Images → Images
  | [], t => t.map (· % 2 ^ rs.length)
  | i :: is, t => match cs[i]? with
    | none => rapidPath rs cs is t
    | some g => rapidCompose rs g.img (rapidPath rs cs is t)

/-- Schnelle Prüfung einer einzelnen Kante, vgl. `Orbit.edge`. -/
def Orbit.rapidEdge (o : Orbit) (rs : Code) (s : Point) (g : Images) (e : Edge) : Bool :=
  match o.points[e.1]? with
  | none => false
  | some t => rapidCompose rs s.img g == rapidPath rs o.autos e.2 t.img

/-- Schnelle Prüfung aller Kanten eines Bahnpunktes, vgl. `Orbit.edges`. -/
def Orbit.rapidEdges (o : Orbit) (rs : Code) (s : Point) : Moves → List Edge → Bool
  | [], _ => true
  | _ :: _, [] => false
  | g :: gs, e :: es => o.rapidEdge rs s g e && o.rapidEdges rs s gs es

variable {G : Type} [Group G] {rs : Code} {xs : List G}

/-- Die schnelle Wegauswertung stimmt mit `path` überein. -/
theorem rapidPath_eq (hp : Presents rs xs) (hb : Bounded rs) (cs : List Change)
    (is : List ℕ) (t : Images) : rapidPath rs cs is t = path rs cs is t := by
  induction is with
  | nil => simp only [rapidPath, path]
  | cons i is ih =>
    -- Fallunterscheidung, ob der Index einen Erzeugerwechsel bezeichnet.
    cases h : cs[i]? with
    | none => simp only [rapidPath, path, h, ih]
    | some g => simp only [rapidPath, path, h, ih, rapidCompose_eq hp hb]

/-- Die schnelle Prüfung einer Kante stimmt mit `Orbit.edge` überein. -/
theorem Orbit.rapidEdge_eq (hp : Presents rs xs) (hb : Bounded rs) (o : Orbit)
    (s : Point) (g : Images) (e : Edge) : o.rapidEdge rs s g e = o.edge rs s g e := by
  cases h : o.points[e.1]? with
  | none => simp only [Orbit.rapidEdge, Orbit.edge, h]
  | some t =>
    simp only [Orbit.rapidEdge, Orbit.edge, h, rapidCompose_eq hp hb, rapidPath_eq hp hb]

/-- Die schnelle Prüfung aller Kanten stimmt mit `Orbit.edges` überein. -/
theorem Orbit.rapidEdges_eq (hp : Presents rs xs) (hb : Bounded rs) (o : Orbit)
    (s : Point) (gs : Moves) (es : List Edge) :
    o.rapidEdges rs s gs es = o.edges rs s gs es := by
  induction gs generalizing es with
  | nil => simp only [Orbit.rapidEdges, Orbit.edges]
  | cons g gs ih =>
    cases es with
    | nil => simp only [Orbit.rapidEdges, Orbit.edges]
    | cons e es =>
      simp only [Orbit.rapidEdges, Orbit.edges, Orbit.rapidEdge_eq hp hb, ih]

end Gruppen2048.PC.Mark
