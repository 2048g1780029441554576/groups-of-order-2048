module

public import Gruppen2048.PcMaskedTriples
public import Gruppen2048.PcPlaneReach

/-!
# Stückweise Zertifikate für die Liste der sortierten Tripel

Die Liste `tripleBases vs` entsteht aus den sortierten Paaren, indem jedes
Paar um alle zulässigen dritten Masken ergänzt wird. Für große Listen
soll der Kern diese Gleichheit nicht in einem Schritt prüfen. Wir
zerlegen die Paarliste daher in Stücke, prüfen jedes Stück für sich mit
dem schnellen Maskentest und setzen die Ergebnisse zusammen.
`TripleChunks` liefert die Tripel selbst, `TripleRoutes` liefert Wege,
deren erste Komponenten die Tripel sind.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Das Ergänzen verträgt sich mit dem Aneinanderhängen zweier Stücke. -/
private theorem flatMap_append_chunks {α β : Type} (f : α → List β) (xs ys : List α) :
    (xs ++ ys).flatMap f = xs.flatMap f ++ ys.flatMap f := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append, List.flatMap_cons, List.flatMap_cons, ih, List.append_assoc]

/-! ## Stücke von Tripeln -/

/-- Zertifikat: Die Paarliste ist in Stücke zerlegt, und zu jedem Stück
ist die Liste der ergänzten Tripel angegeben. -/
inductive TripleChunks (vs : List ℕ) (m : ℕ) :
    List (List ℕ) → List (List ℕ) → Prop
  | nil : TripleChunks vs m [] []
  | cons {pairs rows pairs' rows' : List (List ℕ)} :
      pairs.flatMap (maskedThird vs m) = rows →
      TripleChunks vs m pairs' rows' →
      TripleChunks vs m (pairs ++ pairs') (rows ++ rows')

/-- Die zusammengesetzten Stücke ergeben die Ergänzung der ganzen Paarliste. -/
theorem TripleChunks.flatMap_eq {vs : List ℕ} {m : ℕ} {pairs rows : List (List ℕ)}
    (hc : TripleChunks vs m pairs rows) :
    pairs.flatMap (maskedThird vs m) = rows := by
  induction hc with
  | nil => simp
  | cons h _ ih => rw [flatMap_append_chunks, h, ih]

/-- Ein Zertifikat über allen maskierten Paaren liefert genau die
sortierten Tripel, einschließlich ihrer Reihenfolge. -/
theorem TripleChunks.sound {cs vs : List ℕ} {m : ℕ} {pairs rows : List (List ℕ)}
    (h : spansCheck cs vs m = true) (hp : maskedPlanes vs m = pairs)
    (hc : TripleChunks vs m pairs rows) : rows = tripleBases vs := by
  subst hp
  exact hc.flatMap_eq.symm.trans (maskedTriples_eq h)

/-! ## Stücke von Wegen -/

/-- Zertifikat wie `TripleChunks`, wobei jedes Stück aus Wegen besteht,
deren erste Komponenten die ergänzten Tripel sind. -/
inductive TripleRoutes (vs : List ℕ) (m : ℕ) :
    List (List ℕ) → List PlaneRoute → Prop
  | nil : TripleRoutes vs m [] []
  | cons {pairs : List (List ℕ)} {rows : List PlaneRoute}
      {pairs' : List (List ℕ)} {rows' : List PlaneRoute} :
      pairs.flatMap (maskedThird vs m) = rows.map Prod.fst →
      TripleRoutes vs m pairs' rows' →
      TripleRoutes vs m (pairs ++ pairs') (rows ++ rows')

/-- Die ersten Komponenten aller Wege ergeben die Ergänzung der ganzen
Paarliste. -/
theorem TripleRoutes.flatMap_eq {vs : List ℕ} {m : ℕ} {pairs : List (List ℕ)}
    {rows : List PlaneRoute} (hc : TripleRoutes vs m pairs rows) :
    pairs.flatMap (maskedThird vs m) = rows.map Prod.fst := by
  induction hc with
  | nil => simp
  | cons h _ ih => rw [flatMap_append_chunks, h, ih, List.map_append]

/-- Ein Wegezertifikat über allen maskierten Paaren erfasst genau die
sortierten Tripel, einschließlich ihrer Reihenfolge. -/
theorem TripleRoutes.sound {cs vs : List ℕ} {m : ℕ} {pairs : List (List ℕ)}
    {rows : List PlaneRoute}
    (h : spansCheck cs vs m = true) (hp : maskedPlanes vs m = pairs)
    (hc : TripleRoutes vs m pairs rows) : rows.map Prod.fst = tripleBases vs := by
  subst hp
  exact hc.flatMap_eq.symm.trans (maskedTriples_eq h)

end Gruppen2048.PC
