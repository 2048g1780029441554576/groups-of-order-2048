module

public import Gruppen2048.PcGrowStep
public import Gruppen2048.PcMaskedPlanes

/-!
# Ergänzung einer Fahne mit einem Bitmaskentest

Beim Ergänzen einer Teilbasis prüft `growFlag` für jede Summe, ob sie in der
Liste `vs` liegt. Hier wird diese Suche durch einen einzigen Bittest ersetzt.
Trifft jede zulässige Maske die Bitmaske `m`, so enthält die neue Aufzählung
alle Zeilen der alten. Für die Abdeckung reicht diese Inklusion aus.
Die Ziele aller Zeilen werden in einer gemeinsamen Liste zusammengefasst
und lassen sich abschnittsweise prüfen.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Ergänzt die Teilbasis `bs` um einen kleinsten Vertreter `x` aus `vs`.
Die Zulässigkeit der Summen wird nur mit der Bitmaske `m` geprüft. -/
def growMask (vs bs : List ℕ) (m : ℕ) : List (List ℕ) :=
  (vs.filter fun x => (combos bs).tail.all (fun a =>
    decide (x < (x ^^^ a)) && masked m (x ^^^ a))).map (fun x => x :: bs)

/-- Nach erfolgreicher Prüfung mit `spansCheck` trifft jede zulässige
Maske die Bitmaske `m`. -/
theorem spansCheck_all_masked {cs vs : List ℕ} {m : ℕ}
    (h : spansCheck cs vs m = true) : vs.all (masked m) = true := by
  refine List.all_eq_true.mpr ?_
  intro a ha
  have h1 : vs.contains a = masked m a := spansCheck_eq h (spansCheck_sub h ha)
  have h2 : vs.contains a = true := List.contains_iff_mem.mpr ha
  exact h1.symm.trans h2

/-- Die Aufzählung mit Bittest enthält alle Zeilen von `growFlag`. -/
theorem growMask_cover {vs bs : List ℕ} {m : ℕ} (hm : vs.all (masked m) = true) :
    growFlag vs bs ⊆ growMask vs bs m := by
  intro c hc
  unfold growFlag at hc
  unfold growMask
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
  obtain ⟨hxv,hxa⟩ := List.mem_filter.mp hx
  have h1 : ∀ a ∈ (combos bs).tail,
      (decide (x < (x ^^^ a)) && vs.contains (x ^^^ a)) = true :=
    List.all_eq_true.mp hxa
  have h2 : ∀ a ∈ (combos bs).tail,
      (decide (x < (x ^^^ a)) && masked m (x ^^^ a)) = true := by
    intro a ha
    have h3 := h1 a ha
    rw [Bool.and_eq_true] at h3 ⊢
    -- Die Summe liegt in `vs` und trifft daher die Bitmaske.
    have h4 : (x ^^^ a) ∈ vs := List.contains_iff_mem.mp h3.2
    exact ⟨h3.1,List.all_eq_true.mp hm _ h4⟩
  exact List.mem_map.mpr
    ⟨x,List.mem_filter.mpr ⟨hxv,List.all_eq_true.mpr h2⟩,rfl⟩

/-- Ein Erweiterungsschritt, bei dem die Ziele aller Zeilen in einer
einzigen Liste zusammengefasst sind. -/
theorem FlagCoverAt.viaMask {p : List ℕ} {t : Code → ℕ → Bool} {rs : Code}
    {k j m : ℕ} {vs : List ℕ} {rows dst : List (List ℕ)}
    (h : FlagCoverAt p k rs rows) (hpos : 0 < p.length)
    (hr : Ready p t rs) (hv : viable rs t = vs) (hm : vs.all (masked m) = true)
    (hj : j < k) (hb : ∀ bs ∈ rows, GoodBasis j vs bs)
    (hw : FlagTargets rs (rows.flatMap fun bs => growMask vs bs m) dst) :
    FlagCoverAt p k rs dst := by
  refine FlagCoverAt.next h hpos hr hv hj hb ?_
  intro bs hbs p' k' G _ cs hcs hh
  have hc : cs ∈ growMask vs bs m := growMask_cover (bs := bs) hm hcs
  have hmem : cs ∈ rows.flatMap (fun bs => growMask vs bs m) :=
    List.mem_flatMap.mpr ⟨bs,hbs,hc⟩
  exact hw hmem hh

/-- Alle mit dem Bittest gebildeten Ergänzungen der Zeilen `rows` lassen
sich auf die Zielzeilen `dst` bringen. -/
def MaskTargets (rs : Code) (vs : List ℕ) (m : ℕ) (rows dst : List (List ℕ)) : Prop :=
  FlagTargets rs (rows.flatMap fun bs => growMask vs bs m) dst

/-- Die gemeinsame Bedingung ist gleichwertig zur Bedingung für jede
einzelne Zeile. -/
theorem maskTargets_iff {rs : Code} {vs : List ℕ} {m : ℕ} {rows dst : List (List ℕ)} :
    MaskTargets rs vs m rows dst ↔
      ∀ bs ∈ rows, FlagTargets rs (growMask vs bs m) dst := by
  constructor
  · intro h bs hbs p k G _ cs hcs hh
    have hmem : cs ∈ rows.flatMap (fun bs => growMask vs bs m) :=
      List.mem_flatMap.mpr ⟨bs,hbs,hcs⟩
    exact h hmem hh
  · intro h p k G _ cs hcs hh
    obtain ⟨bs,hbs,hc⟩ := List.mem_flatMap.mp hcs
    exact h bs hbs hc hh

/-- Ohne Zeilen ist nichts zu zeigen. -/
theorem MaskTargets.nil {rs : Code} {vs : List ℕ} {m : ℕ} {dst : List (List ℕ)} :
    MaskTargets rs vs m [] dst := by
  refine maskTargets_iff.mpr ?_
  intro bs hbs
  simp at hbs

/-- Eine einzelne Zeile wird vorne ergänzt. -/
theorem MaskTargets.cons {rs : Code} {vs bs : List ℕ} {m : ℕ}
    {rows dst : List (List ℕ)}
    (h : FlagTargets rs (growMask vs bs m) dst) (h' : MaskTargets rs vs m rows dst) :
    MaskTargets rs vs m (bs :: rows) dst := by
  refine maskTargets_iff.mpr ?_
  intro cs hcs
  rcases List.mem_cons.mp hcs with he | hr
  · rw [he]
    exact h
  · exact maskTargets_iff.mp h' cs hr

/-- Zwei Abschnitte der Zeilenliste dürfen getrennt geprüft werden. -/
theorem MaskTargets.append {rs : Code} {vs : List ℕ} {m : ℕ}
    {rows ts dst : List (List ℕ)}
    (h : MaskTargets rs vs m rows dst) (h' : MaskTargets rs vs m ts dst) :
    MaskTargets rs vs m (rows ++ ts) dst := by
  refine maskTargets_iff.mpr ?_
  intro bs hbs
  rcases List.mem_append.mp hbs with hs | ht
  · exact maskTargets_iff.mp h bs hs
  · exact maskTargets_iff.mp h' bs ht

/-- Eine erfolgreiche Prüfung der Wege liefert die Ziele, wenn die
Startzeilen genau die Aufzählung mit Bittest sind. -/
theorem MaskTargets.routes {rs : Code} {vs : List ℕ} {m : ℕ}
    {rows dst : List (List ℕ)} {as : Mark.LineTable} {z : BasisTree}
    {routes : List PlaneRoute} (hb : Bounded rs) (ha : GoodActions rs as)
    (hc : routesCheck z as routes = true)
    (hs : routes.map Prod.fst = rows.flatMap fun bs => growMask vs bs m)
    (hz : z.rows = dst) : MaskTargets rs vs m rows dst := by
  unfold MaskTargets
  exact FlagTargets.routes hb ha hc hs hz

/-- Es genügt, dass jede Ergänzung unter den Startzeilen der Wege vorkommt.
Reihenfolge und zusätzliche Wege spielen dabei keine Rolle. -/
theorem MaskTargets.routes_subset {rs : Code} {vs : List ℕ} {m : ℕ}
    {rows dst : List (List ℕ)} {as : Mark.LineTable} {z : BasisTree}
    {routes : List PlaneRoute} (hb : Bounded rs) (ha : GoodActions rs as)
    (hc : routesCheck z as routes = true)
    (hs : ∀ bs ∈ rows, ∀ cs ∈ growMask vs bs m, cs ∈ routes.map Prod.fst)
    (hz : z.rows = dst) : MaskTargets rs vs m rows dst := by
  have hr : FlagTargets rs (routes.map Prod.fst) dst :=
    FlagTargets.routes hb ha hc rfl hz
  intro p k G _ cs hcs hh
  obtain ⟨bs,hbs,hmem⟩ := List.mem_flatMap.mp hcs
  exact hr (hs bs hbs cs hmem) hh

/-- Der Erweiterungsschritt mit einer zusammengesetzten Zielbedingung. -/
theorem FlagCoverAt.viaMaskTargets {p : List ℕ} {t : Code → ℕ → Bool} {rs : Code}
    {k j m : ℕ} {vs : List ℕ} {rows dst : List (List ℕ)}
    (h : FlagCoverAt p k rs rows) (hpos : 0 < p.length)
    (hr : Ready p t rs) (hv : viable rs t = vs) (hm : vs.all (masked m) = true)
    (hj : j < k) (hb : ∀ bs ∈ rows, GoodBasis j vs bs)
    (hw : MaskTargets rs vs m rows dst) : FlagCoverAt p k rs dst := by
  unfold MaskTargets at hw
  exact FlagCoverAt.viaMask h hpos hr hv hm hj hb hw

/-- Der Erweiterungsschritt direkt aus einer einzigen Prüfung der Wege. -/
theorem FlagCoverAt.viaMaskRoutes {p : List ℕ} {t : Code → ℕ → Bool} {rs : Code}
    {k j m : ℕ} {vs : List ℕ} {rows dst : List (List ℕ)}
    {as : Mark.LineTable} {z : BasisTree} {routes : List PlaneRoute}
    (h : FlagCoverAt p k rs rows) (hpos : 0 < p.length)
    (hr : Ready p t rs) (hv : viable rs t = vs) (hm : vs.all (masked m) = true)
    (hj : j < k) (hb : ∀ bs ∈ rows, GoodBasis j vs bs)
    (hbd : Bounded rs) (ha : GoodActions rs as)
    (hc : routesCheck z as routes = true)
    (hs : routes.map Prod.fst = rows.flatMap fun bs => growMask vs bs m)
    (hz : z.rows = dst) : FlagCoverAt p k rs dst :=
  FlagCoverAt.viaMaskTargets h hpos hr hv hm hj hb
    (MaskTargets.routes hbd ha hc hs hz)

end Gruppen2048.PC
