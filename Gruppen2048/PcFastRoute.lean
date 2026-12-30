module

public import Gruppen2048.PcFastInterface

/-!
# Wege zwischen Maskenbasen mit schnellen Nachschlagefunktionen

Die Wirkungen werden hier durch Funktionen vom Typ `Mark.FastLine` dargestellt
statt durch Listen. Unter `Mark.GoodTable fs as` stimmt jede Prüfung als
boolescher Wert mit ihrer indizierten Fassung aus `PcIndexedRoute` überein.
Die Korrektheitssätze werden dadurch unmittelbar übertragen.
-/

@[expose] public section

namespace Gruppen2048.PC

open Mark

/-- Wie `goesAt`, jedoch mit einer Nachschlagefunktion je Wirkung.
Die sehr kurze Liste der Wirkungen wird weiterhin direkt indiziert. -/
def fastGoes (fs : Mark.FastTable) (b c : List ℕ) (i : ℕ) (js : List ℕ) : Bool :=
  match fs[i]? with
  | none => false
  | some f => Mark.fastWitnesses f (combos b).tail (combos c).tail js

/-- Wie `indexedPath`, jedoch mit `fastGoes` in jedem Schritt. -/
def fastPath (fs : Mark.FastTable) (dst : List ℕ) :
    List ℕ → List (ℕ × List ℕ) → List (List ℕ) → Bool
  | b, [], [] => b == dst
  | b, (i, c) :: ps, js :: jss => fastGoes fs b c i js && fastPath fs dst c ps jss
  | _, [], _ :: _ => false
  | _, (_, _) :: _, [] => false

/-- Wie `routesAt`, jedoch mit `fastPath` für jeden Weg. -/
def fastRoutes (z : BasisTree) (fs : Mark.FastTable) :
    List PlaneRoute → List (List (List ℕ)) → Bool
  | [], [] => true
  | r :: routes, s :: steps =>
    fastPath fs (z.pick r.2.1) r.1 r.2.2 s && fastRoutes z fs routes steps
  | [], _ :: _ => false
  | _ :: _, [] => false

/-- In passenden Tabellen fehlen an jeder Stelle entweder beide Einträge,
oder beide sind vorhanden und beschreiben dieselbe Wirkung. -/
theorem fastTable_lookup {fs : Mark.FastTable} {as : Mark.LineTable}
    (h : Mark.GoodTable fs as) (i : ℕ) :
    (fs[i]? = none ∧ as[i]? = none) ∨
      ∃ f a, fs[i]? = some f ∧ as[i]? = some a ∧ Mark.LookupOf f a := by
  unfold Mark.GoodTable at h
  induction h generalizing i with
  | nil => exact Or.inl ⟨by simp, by simp⟩
  | @cons f a fs as hf ht ih =>
    cases i with
    | zero => exact Or.inr ⟨f, a, by simp, by simp, hf⟩
    | succ n => simpa only [List.getElem?_cons_succ] using ih n

/-- Der schnelle Schritt stimmt mit dem indizierten Schritt überein. -/
theorem fastGoes_eq {fs : Mark.FastTable} {as : Mark.LineTable}
    (ha : Mark.GoodTable fs as) (b c : List ℕ) (i : ℕ) (js : List ℕ) :
    fastGoes fs b c i js = goesAt as b c i js := by
  rcases fastTable_lookup ha i with ⟨hf, hl⟩ | ⟨f, a, hf, hl, hfa⟩
  · simp only [fastGoes, goesAt, hf, hl]
  · simp only [fastGoes, goesAt, hf, hl]
    exact Mark.fastWitnesses_eq hfa (combos b).tail (combos c).tail js

/-- Der schnelle Weg stimmt mit dem indizierten Weg überein. -/
theorem fastPath_eq {fs : Mark.FastTable} {as : Mark.LineTable}
    (ha : Mark.GoodTable fs as) (dst : List ℕ) :
    ∀ (b : List ℕ) (ps : List (ℕ × List ℕ)) (jss : List (List ℕ)),
      fastPath fs dst b ps jss = indexedPath as dst b ps jss
  | _, [], [] => by simp only [fastPath, indexedPath]
  | b, (i, c) :: ps, js :: jss => by
    -- Der erste Schritt wird direkt ersetzt, der Rest folgt rekursiv.
    simp only [fastPath, indexedPath, fastGoes_eq ha, fastPath_eq ha dst c ps jss]
  | _, [], _ :: _ => by simp only [fastPath, indexedPath]
  | _, (_, _) :: _, [] => by simp only [fastPath, indexedPath]

/-- Die schnelle Prüfung aller Wege stimmt mit `routesAt` überein. -/
theorem fastRoutes_eq (z : BasisTree) {fs : Mark.FastTable} {as : Mark.LineTable}
    (ha : Mark.GoodTable fs as) :
    ∀ (routes : List PlaneRoute) (steps : List (List (List ℕ))),
      fastRoutes z fs routes steps = routesAt z as routes steps
  | [], [] => by simp only [fastRoutes, routesAt]
  | r :: routes, s :: steps => by
    simp only [fastRoutes, routesAt, fastPath_eq ha, fastRoutes_eq z ha routes steps]
  | [], _ :: _ => by simp only [fastRoutes, routesAt]
  | _ :: _, [] => by simp only [fastRoutes, routesAt]

/-- Ein schneller Schritt ist ein gültiger Schritt der ursprünglichen Prüfung. -/
theorem fastGoes_sound {fs : Mark.FastTable} {as : Mark.LineTable}
    {b c : List ℕ} {i : ℕ} {js : List ℕ} (ha : Mark.GoodTable fs as)
    (h : fastGoes fs b c i js = true) : goes as b c i = true :=
  goesAt_sound ((fastGoes_eq ha b c i js).symm.trans h)

/-- Ein schnell geprüfter Weg besteht die ursprüngliche Prüfung. -/
theorem fastPath_sound {fs : Mark.FastTable} {as : Mark.LineTable} {dst b : List ℕ}
    {ps : List (ℕ × List ℕ)} {jss : List (List ℕ)} (ha : Mark.GoodTable fs as)
    (h : fastPath fs dst b ps jss = true) : pathCheck as dst b ps = true :=
  indexedPath_sound b ps jss ((fastPath_eq ha dst b ps jss).symm.trans h)

/-- Eine geprüfte Liste enthält genauso viele Wege wie Zeugentabellen. -/
theorem fastRoutes_length {z : BasisTree} {fs : Mark.FastTable} {as : Mark.LineTable}
    {routes : List PlaneRoute} {steps : List (List (List ℕ))}
    (ha : Mark.GoodTable fs as) (h : fastRoutes z fs routes steps = true) :
    routes.length = steps.length :=
  routesAt_length ((fastRoutes_eq z ha routes steps).symm.trans h)

/-- Jeder schnell geprüfte Weg überträgt die Beschreibung auf seine Zielbasis. -/
theorem fastRoutes_route {rs : Code} {fs : Mark.FastTable} {as : Mark.LineTable}
    {z : BasisTree} {routes : List PlaneRoute} {steps : List (List (List ℕ))}
    (hb : Bounded rs) (hg : GoodActions rs as) (ha : Mark.GoodTable fs as)
    (hc : fastRoutes z fs routes steps = true) {p : List ℕ} {k : ℕ}
    {G : Type} [Group G] {r : PlaneRoute} (hr : r ∈ routes)
    (h : HasBasis p k G (rs, r.1)) : HasBasis p k G (rs, z.pick r.2.1) :=
  routesAt_route hb hg ((fastRoutes_eq z ha routes steps).symm.trans hc) hr h

/-- Die schnelle Prüfung aller Wege ist korrekt für `routesCheck`. -/
theorem fastRoutes_sound {z : BasisTree} {fs : FastTable} {as : LineTable}
    {rs : List PlaneRoute} {steps : List (List (List ℕ))}
    (ha : GoodTable fs as) (h : fastRoutes z fs rs steps = true) :
    routesCheck z as rs = true :=
  routesAt_sound ((fastRoutes_eq z ha rs steps).symm.trans h)

end Gruppen2048.PC
