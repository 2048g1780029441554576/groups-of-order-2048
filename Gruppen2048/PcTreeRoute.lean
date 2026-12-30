module

public import Gruppen2048.PcTreeCarry
public import Gruppen2048.PcIndexedRoute

/-!
# Wege zwischen Maskenbasen mit Baumindizierung

Die indizierten Zeugen eines Wegs werden hier mit `treeWitnesses` geprüft,
also ohne wiederholten linearen Zugriff auf die Teilsummenlisten. Jede
Prüfung stimmt als boolescher Wert mit ihrer Fassung aus `PcIndexedRoute`
überein, so dass deren Korrektheitssätze unmittelbar übertragen werden.
Dazu kommt der bahnweise Aufbau einer Trennung mit `treeTrappedAt`.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Wie `goesAt`, jedoch mit Baumindizierung der Teilsummen.
Die sehr kurze Liste der Wirkungen wird weiterhin direkt indiziert. -/
def treeGoes (as : Mark.LineTable) (b c : List ℕ) (i : ℕ) (js : List ℕ) : Bool :=
  match as[i]? with
  | none => false
  | some a => Mark.treeWitnesses a (combos b).tail (combos c).tail js

/-- Wie `indexedPath`, jedoch mit `treeGoes` in jedem Schritt. -/
def treePath (as : Mark.LineTable) (dst : List ℕ) :
    List ℕ → List (ℕ × List ℕ) → List (List ℕ) → Bool
  | b, [], [] => b == dst
  | b, (i, c) :: ps, js :: jss => treeGoes as b c i js && treePath as dst c ps jss
  | _, [], _ :: _ => false
  | _, (_, _) :: _, [] => false

/-- Wie `routesAt`, jedoch mit `treePath` für jeden Weg. -/
def treeRoutes (z : BasisTree) (as : Mark.LineTable) :
    List PlaneRoute → List (List (List ℕ)) → Bool
  | [], [] => true
  | r :: routes, s :: steps =>
    treePath as (z.pick r.2.1) r.1 r.2.2 s && treeRoutes z as routes steps
  | [], _ :: _ => false
  | _ :: _, [] => false

/-- Der Schritt mit Baumindizierung stimmt mit dem indizierten Schritt überein. -/
theorem treeGoes_eq (as : Mark.LineTable) (b c : List ℕ) (i : ℕ) (js : List ℕ) :
    treeGoes as b c i js = goesAt as b c i js := by
  cases ha : as[i]? with
  | none => simp only [treeGoes, goesAt, ha]
  | some a =>
    simp only [treeGoes, goesAt, ha]
    exact Mark.treeWitnesses_eq a (combos b).tail (combos c).tail js

/-- Der Weg mit Baumindizierung stimmt mit dem indizierten Weg überein. -/
theorem treePath_eq (as : Mark.LineTable) (dst : List ℕ) :
    ∀ (b : List ℕ) (ps : List (ℕ × List ℕ)) (jss : List (List ℕ)),
      treePath as dst b ps jss = indexedPath as dst b ps jss
  | _, [], [] => by simp only [treePath, indexedPath]
  | b, (i, c) :: ps, js :: jss => by
    -- Der erste Schritt wird direkt ersetzt, der Rest folgt rekursiv.
    simp only [treePath, indexedPath, treeGoes_eq, treePath_eq as dst c ps jss]
  | _, [], _ :: _ => by simp only [treePath, indexedPath]
  | _, (_, _) :: _, [] => by simp only [treePath, indexedPath]

/-- Die Prüfung aller Wege mit Baumindizierung stimmt mit `routesAt` überein. -/
theorem treeRoutes_eq (z : BasisTree) (as : Mark.LineTable) :
    ∀ (routes : List PlaneRoute) (steps : List (List (List ℕ))),
      treeRoutes z as routes steps = routesAt z as routes steps
  | [], [] => by simp only [treeRoutes, routesAt]
  | r :: routes, s :: steps => by
    simp only [treeRoutes, routesAt, treePath_eq, treeRoutes_eq z as routes steps]
  | [], _ :: _ => by simp only [treeRoutes, routesAt]
  | _ :: _, [] => by simp only [treeRoutes, routesAt]

/-- Ein Schritt mit Baumindizierung ist ein gültiger Schritt der ursprünglichen Prüfung. -/
theorem treeGoes_sound {as : Mark.LineTable} {b c : List ℕ} {i : ℕ} {js : List ℕ}
    (h : treeGoes as b c i js = true) : goes as b c i = true :=
  goesAt_sound ((treeGoes_eq as b c i js).symm.trans h)

/-- Ein Weg mit Baumindizierung besteht die ursprüngliche Prüfung. -/
theorem treePath_sound {as : Mark.LineTable} {dst b : List ℕ}
    {ps : List (ℕ × List ℕ)} {jss : List (List ℕ)}
    (h : treePath as dst b ps jss = true) : pathCheck as dst b ps = true :=
  indexedPath_sound b ps jss ((treePath_eq as dst b ps jss).symm.trans h)

/-- Die Prüfung aller Wege mit Baumindizierung ist korrekt für `routesCheck`. -/
theorem treeRoutes_sound {z : BasisTree} {as : Mark.LineTable}
    {routes : List PlaneRoute} {steps : List (List (List ℕ))}
    (h : treeRoutes z as routes steps = true) : routesCheck z as routes = true :=
  routesAt_sound ((treeRoutes_eq z as routes steps).symm.trans h)

/-- Eine geprüfte Liste enthält genauso viele Wege wie Zeugentabellen. -/
theorem treeRoutes_length {z : BasisTree} {as : Mark.LineTable}
    {routes : List PlaneRoute} {steps : List (List (List ℕ))}
    (h : treeRoutes z as routes steps = true) : routes.length = steps.length :=
  routesAt_length ((treeRoutes_eq z as routes steps).symm.trans h)

/-- Jeder mit Baumindizierung geprüfte Weg überträgt die Beschreibung auf seine Zielbasis. -/
theorem treeRoutes_route {rs : Code} {as : Mark.LineTable} {z : BasisTree}
    {routes : List PlaneRoute} {steps : List (List (List ℕ))}
    (hb : Bounded rs) (ha : GoodActions rs as)
    (hc : treeRoutes z as routes steps = true) {p : List ℕ} {k : ℕ}
    {G : Type} [Group G] {r : PlaneRoute} (hr : r ∈ routes)
    (h : HasBasis p k G (rs, r.1)) : HasBasis p k G (rs, z.pick r.2.1) :=
  routesCheck_route hb ha (treeRoutes_sound hc) hr h

end Gruppen2048.PC

namespace Gruppen2048.PC.Mark

/-- Eine mit Baumindizierung geprüfte Bahn wird vor eine bereits geprüfte
Trennung gesetzt. Damit lassen sich große Tabellen bahnweise prüfen. -/
theorem treeSeparated_cons {vs : List ℕ} {as : LineTable} {ts : List Lines} {bs : List ℕ}
    {rs : List (List Dest)} {tss : List (List Lines)} {bss : List (List ℕ)}
    (h : treeTrappedAt vs as ts bs rs = true) (ha : bss.all (avoids ts) = true)
    (h' : separates vs as tss bss = true) :
    separates vs as (ts :: tss) (bs :: bss) = true :=
  separates_cons_at ((treeTrappedAt_eq vs as ts bs rs).symm.trans h) ha h'

end Gruppen2048.PC.Mark
