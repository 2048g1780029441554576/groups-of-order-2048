module

public import Gruppen2048.PcBasisCandidate

/-!
# Erreichbarkeit von Maskenbasen über geprüfte Wege

Eine Tabelle geprüfter Wirkungen verschiebt Maskenbasen schrittweise.
Ein Weg besteht aus Tabellenindizes und Zwischenbasen und endet in einer
Zielbasis. Die Zielbasen liegen in einem Binärbaum, sodass der Zugriff
ohne Maschinenfelder nur logarithmisch viele Schritte braucht.
Alle Sätze liegen im Namensraum `Gruppen2048.PC`, damit die Punktnotation
für `HasBasis` und `BasisCover` verfügbar bleibt.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Binärbaum mit Maskenbasen an den Blättern. -/
inductive BasisTree where
  | leaf (bs : List ℕ)
  | fork (l r : BasisTree)

/-- Alle Basen des Baums von links nach rechts. -/
def BasisTree.rows : BasisTree → List (List ℕ)
  | .leaf bs => [bs]
  | .fork l r => l.rows ++ r.rows

/-- Zugriff über die Binärziffern des Index, beginnend mit der niedrigsten. -/
def BasisTree.pick : BasisTree → ℕ → List ℕ
  | .leaf bs, _ => bs
  | .fork l r, n => if n % 2 = 0 then l.pick (n/2) else r.pick (n/2)

/-- Jeder Zugriff liefert eine Basis des Baums, auch bei zu großem Index. -/
theorem BasisTree.mem (z : BasisTree) (n : ℕ) : z.pick n ∈ z.rows := by
  induction z generalizing n with
  | leaf bs => simp [BasisTree.pick, BasisTree.rows]
  | fork l r hl hr =>
    simp only [BasisTree.pick, BasisTree.rows]
    split
    · exact List.mem_append.mpr (Or.inl (hl _))
    · exact List.mem_append.mpr (Or.inr (hr _))

/-- Die Wirkung mit Index `i` führt die Teilsummen von `b` auf die von `c`. -/
def goes (as : Mark.LineTable) (b c : List ℕ) (i : ℕ) : Bool :=
  match as[i]? with
  | none => false
  | some a => Mark.carries a (combos b).tail (combos c).tail

/-- Prüft einen Weg von einer Ausgangsbasis zur Zielbasis `dst`. -/
def pathCheck (as : Mark.LineTable) (dst : List ℕ) : List ℕ → List (ℕ × List ℕ) → Bool
  | b, [] => b == dst
  | b, (i,c)::ps => goes as b c i && pathCheck as dst c ps

/-- Jede Zeile der Tabelle stammt von einem geprüften Erzeugerwechsel. -/
def GoodActions (rs : Code) (as : Mark.LineTable) : Prop :=
  ∀ a ∈ as, ∃ g pre, Mark.quickMap rs rs g pre = true ∧ Mark.LineAction rs g a

/-- Die leere Tabelle ist zulässig. -/
theorem GoodActions.nil (rs : Code) : GoodActions rs [] := by
  intro a ha
  cases ha

/-- Eine zulässige Tabelle darf um eine geprüfte Wirkung verlängert werden. -/
theorem GoodActions.cons {rs : Code} {as : Mark.LineTable} {a : List (ℕ × ℕ)}
    {g pre : Mark.Images} (hg : Mark.quickMap rs rs g pre = true)
    (hl : Mark.LineAction rs g a) (h : GoodActions rs as) : GoodActions rs (a :: as) := by
  intro b hm
  rcases List.mem_cons.mp hm with he | ht
  · rw [he]
    exact ⟨g,pre,hg,hl⟩
  · exact h b ht

/-- Ein erfolgreicher Schritt benutzt eine Zeile der Tabelle. -/
theorem goes_sound {as : Mark.LineTable} {b c : List ℕ} {i : ℕ}
    (h : goes as b c i = true) :
    ∃ a ∈ as, Mark.carries a (combos b).tail (combos c).tail = true := by
  unfold goes at h
  split at h
  · exact absurd h Bool.false_ne_true
  · rename_i a he
    exact ⟨a,List.mem_of_getElem? he,h⟩

/-- Entlang eines geprüften Wegs bleibt die Beschreibung der Gruppe erhalten. -/
theorem pathCheck_sound {rs : Code} {as : Mark.LineTable} {p : List ℕ} {k : ℕ}
    {G : Type} [Group G] {bs ds : List ℕ} {ps : List (ℕ × List ℕ)}
    (hb : Bounded rs) (ha : GoodActions rs as)
    (hc : pathCheck as ds bs ps = true) (h : HasBasis p k G (rs,bs)) :
    HasBasis p k G (rs,ds) := by
  induction ps generalizing bs with
  | nil =>
    simp only [pathCheck, beq_iff_eq] at hc
    subst hc
    exact h
  | cons q ps ih =>
    obtain ⟨i,c⟩ := q
    simp only [pathCheck, Bool.and_eq_true] at hc
    obtain ⟨a,hm,hs⟩ := goes_sound hc.1
    obtain ⟨g,pre,hg,hl⟩ := ha a hm
    -- Der erste Schritt verschiebt die Basis, der Rest folgt induktiv.
    exact ih hc.2 (h.slide hb hg hl hs)

/-- Ausgangsbasis, Index der Zielbasis im Baum und Weg dorthin. -/
abbrev PlaneRoute := List ℕ × ℕ × List (ℕ × List ℕ)

/-- Prüft sämtliche Wege einer Liste. -/
def routesCheck (z : BasisTree) (as : Mark.LineTable) (routes : List PlaneRoute) : Bool :=
  routes.all fun r => pathCheck as (z.pick r.2.1) r.1 r.2.2

/-- Jeder einzelne Weg einer geprüften Liste führt zu seiner Zielbasis. -/
theorem routesCheck_route {rs : Code} {as : Mark.LineTable} {z : BasisTree}
    {routes : List PlaneRoute} (hb : Bounded rs) (ha : GoodActions rs as)
    (hc : routesCheck z as routes = true) {p : List ℕ} {k : ℕ} {G : Type} [Group G]
    {r : PlaneRoute} (hr : r ∈ routes) (h : HasBasis p k G (rs,r.1)) :
    HasBasis p k G (rs,z.pick r.2.1) := by
  unfold routesCheck at hc
  have hp : pathCheck as (z.pick r.2.1) r.1 r.2.2 = true :=
    List.all_eq_true.mp hc r hr
  exact pathCheck_sound hb ha hp h

/-- Jede Gruppe, die durch eine Ausgangsbasis der geprüften Liste beschrieben
wird, wird auch durch eine Basis des Baums beschrieben. -/
theorem routesCheck_sound {rs : Code} {as : Mark.LineTable} {z : BasisTree}
    {routes : List PlaneRoute} (hb : Bounded rs) (ha : GoodActions rs as)
    (hc : routesCheck z as routes = true) {p : List ℕ} {k : ℕ} {G : Type} [Group G]
    {bs : List ℕ} (hs : bs ∈ routes.map Prod.fst) (h : HasBasis p k G (rs,bs)) :
    ∃ ds ∈ z.rows, HasBasis p k G (rs,ds) := by
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hs
  subst he
  exact ⟨z.pick r.2.1,z.mem r.2.1,routesCheck_route hb ha hc hr h⟩

/-- Sind alle Basen einer Liste Ausgangspunkte geprüfter Wege, so lässt sich
die Liste durch die Basen des Baums ersetzen. -/
theorem routesCheck_cover {rs : Code} {as : Mark.LineTable} {z : BasisTree}
    {routes : List PlaneRoute} {rows : List (List ℕ)} (hb : Bounded rs)
    (ha : GoodActions rs as) (hc : routesCheck z as routes = true)
    (hs : ∀ bs ∈ rows, bs ∈ routes.map Prod.fst)
    {p : List ℕ} {k : ℕ} {G : Type} [Group G]
    (h : ∃ bs ∈ rows, HasBasis p k G (rs,bs)) :
    ∃ ds ∈ z.rows, HasBasis p k G (rs,ds) := by
  obtain ⟨bs,hm,hbs⟩ := h
  exact routesCheck_sound hb ha hc (hs bs hm) hbs

/-- Eine abdeckende Liste guter Basen darf nach geprüften Wegen durch die
Basen des Baums ersetzt werden: Jede Gruppe der passenden Gestalt mit
Elterncode `rs` wird durch eine Basis des Baums beschrieben. -/
theorem BasisCover.reach {p : List ℕ} {t : Code → ℕ → Bool} {rs : Code} {k : ℕ}
    {vs : List ℕ} {rows : List (List ℕ)} {as : Mark.LineTable} {z : BasisTree}
    {routes : List PlaneRoute} (h : BasisCover k vs rows) (hv : viable rs t = vs)
    (hw : ∀ bs ∈ rows, GoodBasis k vs bs) (hb : Bounded rs) (ha : GoodActions rs as)
    (hc : routesCheck z as routes = true)
    (hs : ∀ bs ∈ rows, bs ∈ routes.map Prod.fst)
    {G : Type} [Group G] [Finite G]
    (hg : HasShape G (p ++ [k])) (hpos : 0 < p.length) (hr : Ready p t rs)
    (hq : HasCode (G ⧸ series G p.length) rs) :
    ∃ ds ∈ z.rows, HasBasis p k G (rs,ds) :=
  routesCheck_cover hb ha hc hs (h.candidates hv hw hg hpos hr hq)

end Gruppen2048.PC
