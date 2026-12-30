module

public import Gruppen2048.CubicRoutes

/-! Kostenbilanz für Routen: Die Summe der Zellwerte über alle Zeilen stimmt
mit den aus der Tabelle abgelesenen Kosten überein. Die Aussagen über `++` und
`flatten` erlauben es, kleine geprüfte Blöcke zusammenzusetzen. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Route

variable {d m k : ℕ} {ps : Places} {gs : List ℕ} {moves : List Move}

/-! ### Gültige Tabellen -/

/-- Die leere Tabelle ist gültig. -/
theorem validTab_nil : validTab d m k ps gs [] := by
  intro r hr
  cases hr

/-- Eine Tabelle ist genau dann gültig, wenn Kopf und Rest gültig sind. -/
theorem validTab_cons {e : Entry} {tab : List Entry} :
    validTab d m k ps gs (e :: tab) ↔
      (admissible d gs e.1 = true ∧ lineCell d m k ps gs e.1.1 e.1.2 = e.2) ∧
        validTab d m k ps gs tab := by
  constructor
  · intro h
    exact ⟨h e (by simp), fun r hr => h r (List.mem_cons_of_mem _ hr)⟩
  · intro h r hr
    rcases List.mem_cons.mp hr with hre | hr
    · rw [hre]
      exact h.1
    · exact h.2 r hr

/-- Teiltabellen gültiger Tabellen sind gültig. -/
theorem validTab_mono {tab tab' : List Entry} (hsub : ∀ e ∈ tab, e ∈ tab')
    (h : validTab d m k ps gs tab') : validTab d m k ps gs tab := by
  intro r hr
  exact h r (hsub r hr)

/-- Gültigkeit einer zusammengesetzten Tabelle. -/
theorem validTab_append {tab tab' : List Entry} :
    validTab d m k ps gs (tab ++ tab') ↔
      validTab d m k ps gs tab ∧ validTab d m k ps gs tab' := by
  constructor
  · intro h
    exact ⟨fun r hr => h r (List.mem_append.mpr (Or.inl hr)),
      fun r hr => h r (List.mem_append.mpr (Or.inr hr))⟩
  · intro h r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact h.1 r hr
    · exact h.2 r hr

/-- Gültigkeit einer aus beliebig vielen Blöcken bestehenden Tabelle. -/
theorem validTab_flatten {tabs : List (List Entry)} :
    validTab d m k ps gs tabs.flatten ↔
      ∀ tab ∈ tabs, validTab d m k ps gs tab := by
  constructor
  · intro h tab htab e he
    exact h e (List.mem_flatten.mpr ⟨tab, htab, he⟩)
  · intro h e he
    obtain ⟨tab, htab, he'⟩ := List.mem_flatten.mp he
    exact h tab htab e he'

/-! ### Geprüfte Zeilen -/

/-- Die boolesche Zeilenprüfung als Aussage. -/
theorem okRow_iff {tab : List Entry} {r : Row} :
    okRow d gs moves tab r = true ↔
      admissible d gs r.1 = true ∧ r.2.1 ∈ tab ∧
        connects moves r.2.2 r.2.1.1 r.1 = true := by
  have hc : tab.contains r.2.1 = true ↔ r.2.1 ∈ tab := by simp
  unfold okRow
  rw [Bool.and_eq_true, Bool.and_eq_true, and_assoc]
  exact and_congr Iff.rfl (and_congr hc Iff.rfl)

/-- Die Prüfung einer Liste bedeutet die Prüfung jeder einzelnen Zeile. -/
theorem parts_iff {tab : List Entry} {rs : List Row} :
    parts d gs moves tab rs = true ↔
      ∀ r ∈ rs, okRow d gs moves tab r = true := by
  unfold parts
  exact List.all_eq_true

/-- Die leere Zeilenliste besteht die Prüfung. -/
theorem parts_nil {tab : List Entry} : parts d gs moves tab [] = true :=
  rfl

/-- Die Prüfung zerfällt in Kopf und Rest. -/
theorem parts_cons {tab : List Entry} {r : Row} {rs : List Row} :
    parts d gs moves tab (r :: rs) =
      (okRow d gs moves tab r && parts d gs moves tab rs) :=
  rfl

/-- Die Prüfung ist mit dem Aneinanderhängen von Zeilen verträglich. -/
theorem parts_append {tab : List Entry} {rs ss : List Row} :
    parts d gs moves tab (rs ++ ss) =
      (parts d gs moves tab rs && parts d gs moves tab ss) := by
  simp only [parts, List.all_append]

/-- Die Prüfung beliebig vieler Zeilenblöcke. -/
theorem parts_flatten {tab : List Entry} {rss : List (List Row)} :
    parts d gs moves tab rss.flatten = true ↔
      ∀ rs ∈ rss, parts d gs moves tab rs = true := by
  constructor
  · intro h rs hrs
    refine parts_iff.mpr ?_
    intro r hr
    exact parts_iff.mp h r (List.mem_flatten.mpr ⟨rs, hrs, hr⟩)
  · intro h
    refine parts_iff.mpr ?_
    intro r hr
    obtain ⟨rs, hrs, hr'⟩ := List.mem_flatten.mp hr
    exact parts_iff.mp (h rs hrs) r hr'

/-- Eine Vergrößerung der Tabelle erhält die Prüfung. -/
theorem parts_mono {tab tab' : List Entry} {rs : List Row}
    (hsub : ∀ e ∈ tab, e ∈ tab') (h : parts d gs moves tab rs = true) :
    parts d gs moves tab' rs = true := by
  refine parts_iff.mpr ?_
  intro r hr
  obtain ⟨ha, hmem, hc⟩ := okRow_iff.mp (parts_iff.mp h r hr)
  exact okRow_iff.mpr ⟨ha, hsub _ hmem, hc⟩

/-- Zwei Blöcke mit eigenen Tabellen lassen sich zu einem Block vereinigen. -/
theorem parts_combine {tab tab' : List Entry} {rs ss : List Row}
    (hr : parts d gs moves tab rs = true)
    (hs : parts d gs moves tab' ss = true) :
    parts d gs moves (tab ++ tab') (rs ++ ss) = true := by
  rw [parts_append, Bool.and_eq_true]
  exact ⟨parts_mono (fun e he => List.mem_append.mpr (Or.inl he)) hr,
    parts_mono (fun e he => List.mem_append.mpr (Or.inr he)) hs⟩

/-! ### Kosten -/

/-- Die leere Zeilenliste kostet nichts. -/
theorem cost_nil : cost [] = 0 :=
  rfl

/-- Die Kosten zerfallen in Kopf und Rest. -/
theorem cost_cons {r : Row} {rs : List Row} :
    cost (r :: rs) = r.2.1.2 + cost rs := by
  simp [cost]

/-- Die Kosten sind additiv unter dem Aneinanderhängen. -/
theorem cost_append {rs ss : List Row} :
    cost (rs ++ ss) = cost rs + cost ss := by
  simp [cost]

/-- Die Kosten beliebig vieler Blöcke sind die Summe der Blockkosten. -/
theorem cost_flatten {rss : List (List Row)} :
    cost rss.flatten = (rss.map cost).sum := by
  induction rss with
  | nil => rfl
  | cons rs rss ih =>
    rw [List.flatten_cons, cost_append, ih, List.map_cons, List.sum_cons]

/-! ### Hauptsatz -/

/-- Ist die Tabelle gültig, besteht jede Zeile die Prüfung und ist der Zellwert
entlang von Routen invariant, so ist die Summe der Zellwerte gleich den
Kosten der Zeilenliste. -/
theorem parts_cost {tab : List Entry} {rs : List Row}
    (ht : validTab d m k ps gs tab) (hr : parts d gs moves tab rs = true)
    (hs : ∀ (js : Path) (p q : Point), admissible d gs p = true →
      admissible d gs q = true → connects moves js p q = true →
        lineCell d m k ps gs p.1 p.2 = lineCell d m k ps gs q.1 q.2) :
    ((rs.map Prod.fst).map (fun p => lineCell d m k ps gs p.1 p.2)).sum =
      cost rs := by
  -- Die beiden Listen stimmen bereits gliedweise überein.
  have h : (rs.map Prod.fst).map (fun p => lineCell d m k ps gs p.1 p.2) =
      rs.map (fun r => r.2.1.2) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro r hrs
    obtain ⟨hq, hmem, hc⟩ := okRow_iff.mp (parts_iff.mp hr r hrs)
    obtain ⟨hp, hv⟩ := ht r.2.1 hmem
    change lineCell d m k ps gs r.1.1 r.1.2 = r.2.1.2
    exact (hs r.2.2 r.2.1.1 r.1 hp hq hc).symm.trans hv
  unfold cost
  exact congrArg List.sum h

/-- Kostenbilanz für zwei Blöcke mit jeweils eigener Tabelle. -/
theorem parts_cost_append {tab tab' : List Entry} {rs ss : List Row}
    (ht : validTab d m k ps gs tab) (ht' : validTab d m k ps gs tab')
    (hr : parts d gs moves tab rs = true)
    (hr' : parts d gs moves tab' ss = true)
    (hs : ∀ (js : Path) (p q : Point), admissible d gs p = true →
      admissible d gs q = true → connects moves js p q = true →
        lineCell d m k ps gs p.1 p.2 = lineCell d m k ps gs q.1 q.2) :
    (((rs ++ ss).map Prod.fst).map
      (fun p => lineCell d m k ps gs p.1 p.2)).sum = cost rs + cost ss := by
  rw [← cost_append]
  exact parts_cost (validTab_append.mpr ⟨ht, ht'⟩) (parts_combine hr hr') hs

end Gruppen2048.Binary.Third.Pairing.Route
