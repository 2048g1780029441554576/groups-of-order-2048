module

public import Gruppen2048.PcIndexedCarry
public import Gruppen2048.PcPlaneReach

/-!
# Indizierte Zeugen für Wege zwischen Maskenbasen

Die Suche nach passenden Paaren in jedem Schritt eines Wegs wird durch
explizite, bei null beginnende Indizes ersetzt. Die Wege nennen bereits
die Indizes der Wirkungen. Hinzu kommt je Schritt eine Zeugenliste mit
den Positionen der Paare innerhalb der jeweiligen Wirkung.
Alle Sätze liegen im Namensraum `Gruppen2048.PC`, passend zu `routesCheck`.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Indizierter Schritt: `js` nennt je Teilsumme von `c` ein Paar der Wirkung `i`. -/
def goesAt (as : Mark.LineTable) (b c : List ℕ) (i : ℕ) (js : List ℕ) : Bool :=
  match as[i]? with
  | none => false
  | some a => Mark.carryWitnesses a (combos b).tail (combos c).tail js

/-- Prüft einen Weg mit genau einer Zeugenliste je Schritt. -/
def indexedPath (as : Mark.LineTable) (dst : List ℕ) :
    List ℕ → List (ℕ × List ℕ) → List (List ℕ) → Bool
  | b, [], [] => b == dst
  | b, (i, c) :: ps, js :: jss => goesAt as b c i js && indexedPath as dst c ps jss
  | _, [], _ :: _ => false
  | _, (_, _) :: _, [] => false

/-- Prüft sämtliche Wege mit genau einer Zeugentabelle je Weg. -/
def routesAt (z : BasisTree) (as : Mark.LineTable) :
    List PlaneRoute → List (List (List ℕ)) → Bool
  | [], [] => true
  | r :: routes, s :: steps =>
    indexedPath as (z.pick r.2.1) r.1 r.2.2 s && routesAt z as routes steps
  | [], _ :: _ => false
  | _ :: _, [] => false

/-- Ein indizierter Schritt ist ein gültiger Schritt der ursprünglichen Prüfung. -/
theorem goesAt_sound {as : Mark.LineTable} {b c : List ℕ} {i : ℕ} {js : List ℕ}
    (h : goesAt as b c i js = true) : goes as b c i = true := by
  cases ha : as[i]? with
  | none => simp [goesAt, ha] at h
  | some a =>
    simp only [goesAt, ha] at h
    simp only [goes, ha]
    exact Mark.carryWitnesses_sound _ js h

/-- Ein indizierter Weg besteht die ursprüngliche Prüfung. -/
theorem indexedPath_sound {as : Mark.LineTable} {dst : List ℕ} :
    ∀ (b : List ℕ) (ps : List (ℕ × List ℕ)) (jss : List (List ℕ)),
      indexedPath as dst b ps jss = true → pathCheck as dst b ps = true
  | _, [], [], h => by
    simpa only [indexedPath, pathCheck] using h
  | _, (_, c) :: ps, _ :: jss, h => by
    simp only [indexedPath, Bool.and_eq_true] at h
    simp only [pathCheck, Bool.and_eq_true]
    exact ⟨goesAt_sound h.1, indexedPath_sound c ps jss h.2⟩
  | _, [], _ :: _, h => by simp [indexedPath] at h
  | _, (_, _) :: _, [], h => by simp [indexedPath] at h

/-- Ein geprüfter Weg hat genauso viele Schritte wie Zeugenlisten. -/
theorem indexedPath_length {as : Mark.LineTable} {dst : List ℕ} :
    ∀ (b : List ℕ) (ps : List (ℕ × List ℕ)) (jss : List (List ℕ)),
      indexedPath as dst b ps jss = true → ps.length = jss.length
  | _, [], [], _ => rfl
  | _, (_, c) :: ps, _ :: jss, h => by
    simp only [indexedPath, Bool.and_eq_true] at h
    have hl := indexedPath_length c ps jss h.2
    simp only [List.length_cons, hl]
  | _, [], _ :: _, h => by simp [indexedPath] at h
  | _, (_, _) :: _, [], h => by simp [indexedPath] at h

/-- Die indizierte Prüfung aller Wege ist korrekt für `routesCheck`. -/
theorem routesAt_sound {z : BasisTree} {as : Mark.LineTable}
    {routes : List PlaneRoute} {steps : List (List (List ℕ))}
    (h : routesAt z as routes steps = true) : routesCheck z as routes = true := by
  induction routes generalizing steps with
  | nil => simp [routesCheck]
  | cons r routes ih =>
    cases steps with
    | nil => simp [routesAt] at h
    | cons s steps =>
      simp only [routesAt, Bool.and_eq_true] at h
      simp only [routesCheck, List.all_cons, Bool.and_eq_true]
      -- Der erste Weg wird einzeln geprüft, der Rest folgt induktiv.
      exact ⟨indexedPath_sound _ _ _ h.1, ih h.2⟩

/-- Eine geprüfte Liste enthält genauso viele Wege wie Zeugentabellen. -/
theorem routesAt_length {z : BasisTree} {as : Mark.LineTable}
    {routes : List PlaneRoute} {steps : List (List (List ℕ))}
    (h : routesAt z as routes steps = true) : routes.length = steps.length := by
  induction routes generalizing steps with
  | nil =>
    cases steps with
    | nil => rfl
    | cons s steps => simp [routesAt] at h
  | cons r routes ih =>
    cases steps with
    | nil => simp [routesAt] at h
    | cons s steps =>
      simp only [routesAt, Bool.and_eq_true] at h
      have hl := ih h.2
      simp only [List.length_cons, hl]

/-- Jeder indiziert geprüfte Weg überträgt die Beschreibung auf seine Zielbasis. -/
theorem routesAt_route {rs : Code} {as : Mark.LineTable} {z : BasisTree}
    {routes : List PlaneRoute} {steps : List (List (List ℕ))}
    (hb : Bounded rs) (ha : GoodActions rs as)
    (hc : routesAt z as routes steps = true) {p : List ℕ} {k : ℕ}
    {G : Type} [Group G] {r : PlaneRoute} (hr : r ∈ routes)
    (h : HasBasis p k G (rs, r.1)) : HasBasis p k G (rs, z.pick r.2.1) :=
  routesCheck_route hb ha (routesAt_sound hc) hr h

end Gruppen2048.PC
