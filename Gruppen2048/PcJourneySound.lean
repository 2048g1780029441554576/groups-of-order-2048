module

public import Gruppen2048.PcJourney

/-!
# Korrektheit der Maskenwege ohne Zwischenbasen

Eine Wirkung ist hier eine partielle Funktion auf Masken, deren Graph in
einer geprüften Tabelle liegt. Ein Weg schiebt die Liste aller bekannten
Masken weiter. Am Ende genügt es, dass die Teilsummen der Zielbasis in der
verschobenen Liste vorkommen.
-/

@[expose] public section

namespace Gruppen2048.PC.Journey

/-- Fehlt die Wirkung mit Index `i`, so endet der Weg sofort. -/
theorem ride_none {fs : List Action} {ls : List ℕ} {i : ℕ} {js : List ℕ}
    (hi : fs[i]? = none) : ride fs ls (i :: js) = ls := by
  change (match fs[i]? with
    | none => ls
    | some f => ride fs (ls.filterMap f) js) = ls
  simp only [hi]

/-- Eine vorhandene Wirkung wird auf alle bekannten Masken angewendet. -/
theorem ride_some {fs : List Action} {ls : List ℕ} {i : ℕ} {js : List ℕ}
    {f : Action} (hi : fs[i]? = some f) :
    ride fs ls (i :: js) = ride fs (ls.filterMap f) js := by
  change (match fs[i]? with
    | none => ls
    | some f => ride fs (ls.filterMap f) js) = ride fs (ls.filterMap f) js
  simp only [hi]

/-- Die Bildliste einer geprüften Wirkung wird von ihrer Tabelle getragen. -/
theorem carries_filterMap {f : Action} {a : List (ℕ × ℕ)} (hv : Verified f a)
    (ls : List ℕ) : Mark.carries a ls (ls.filterMap f) = true := by
  unfold Mark.carries
  refine List.all_eq_true.mpr ?_
  intro y hy
  obtain ⟨x, hx, hxy⟩ := List.mem_filterMap.mp hy
  have hm : (x, y) ∈ a := hv x y hxy
  exact List.any_eq_true.mpr ⟨(x, y), hm, by simp [hx]⟩

/-- Entlang eines Wegs bleiben alle verschobenen Masken unterstützt. -/
theorem ride_sound {G H : Type} [Group G] [Group H] {φ : G →* H} {rs : Code}
    {fs : List Action} {as : Mark.LineTable} (hb : Bounded rs)
    (ha : GoodActions rs as) (hf : Acts fs as) (js : List ℕ) :
    ∀ ls : List ℕ, SupportsLines φ rs ls → SupportsLines φ rs (ride fs ls js) := by
  induction js with
  | nil =>
    intro ls h
    exact h
  | cons i js ih =>
    intro ls h
    cases hi : fs[i]? with
    | none =>
      rw [ride_none hi]
      exact h
    | some f =>
      rw [ride_some hi]
      -- Die Wirkung gehört zu einem geprüften Wechsel der Erzeuger.
      obtain ⟨a, haa, hv⟩ := hf f (List.mem_of_getElem? hi)
      obtain ⟨g, pre, hg, hl⟩ := ha a haa
      exact ih (ls.filterMap f) (h.step hb hg hl (carries_filterMap hv ls))

/-- Nach erfolgreicher Prüfung liegt jede nichtleere Teilsumme der Zielbasis
in der verschobenen Maskenliste. -/
theorem covers_mem {z : BasisTree} {fs : List Action} {b : List ℕ} {u : Ticket}
    (hc : covers z fs b u = true) :
    ∀ a ∈ (combos (z.pick u.1)).tail, a ∈ ride fs (combos b).tail u.2 := by
  intro a ha
  have h1 : ((combos (z.pick u.1)).tail.all
      fun x => (ride fs (combos b).tail u.2).contains x) = true := hc
  have h2 : (ride fs (combos b).tail u.2).contains a = true :=
    List.all_eq_true.mp h1 a ha
  exact List.contains_iff_mem.mp h2

/-- Ein geprüfter Weg überführt die Ausgangsbasis in die gewählte Zielbasis. -/
theorem covers_sound {rs : Code} {z : BasisTree} {fs : List Action}
    {as : Mark.LineTable} {b : List ℕ} {u : Ticket} (hb : Bounded rs)
    (ha : GoodActions rs as) (hf : Acts fs as) (hc : covers z fs b u = true)
    {p : List ℕ} {k : ℕ} {G : Type} [Group G] (hh : HasBasis p k G (rs, b)) :
    HasBasis p k G (rs, z.pick u.1) := by
  obtain ⟨H, iH, hs, φ, xs, hφ, hk, hp, hl⟩ := hh
  have h0 : SupportsLines φ rs (combos b).tail := ⟨xs, hp, hl⟩
  -- Die Projektion bleibt gleich, nur die Erzeugerliste wird gewechselt.
  obtain ⟨ys, hy, hm⟩ := ride_sound hb ha hf u.2 _ h0
  refine ⟨H, iH, hs, φ, ys, hφ, hk, hy, ?_⟩
  intro a haa
  exact hm a (covers_mem hc a haa)

/-- Zerlegung der Prüfung an der ersten Zeile. -/
theorem check_cons {z : BasisTree} {fs : List Action} {b : List ℕ}
    {rows : List (List ℕ)} {u : Ticket} {us : List Ticket} :
    check z fs (b :: rows) (u :: us) = true ↔
      covers z fs b u = true ∧ check z fs rows us = true := by
  change (covers z fs b u && check z fs rows us) = true ↔ _
  rw [Bool.and_eq_true]

/-- Zu jeder Zeile muss eine Fahrkarte vorhanden sein. -/
theorem check_cons_nil {z : BasisTree} {fs : List Action} {b : List ℕ}
    {rows : List (List ℕ)} (h : check z fs (b :: rows) [] = true) : False := by
  have h0 : false = true := h
  exact Bool.false_ne_true h0

/-- Überzählige Fahrkarten werden abgelehnt. -/
theorem check_nil_cons {z : BasisTree} {fs : List Action} {u : Ticket}
    {us : List Ticket} (h : check z fs [] (u :: us) = true) : False := by
  have h0 : false = true := h
  exact Bool.false_ne_true h0

/-- Fassung des Hauptsatzes mit ausdrücklichen Listen für die Induktion. -/
theorem sound_all {rs : Code} {z : BasisTree} {fs : List Action}
    {as : Mark.LineTable} (hb : Bounded rs) (ha : GoodActions rs as)
    (hf : Acts fs as) (rows : List (List ℕ)) :
    ∀ us : List Ticket, check z fs rows us = true → FlagTargets rs rows z.rows := by
  induction rows with
  | nil =>
    intro us _ p k G _ bs hbs
    cases hbs
  | cons b rows ih =>
    intro us hc
    cases us with
    | nil => exact (check_cons_nil hc).elim
    | cons u us =>
      obtain ⟨h1, h2⟩ := check_cons.mp hc
      intro p k G _ bs hbs hh
      rcases List.mem_cons.mp hbs with he | ht
      · rw [he] at hh
        exact ⟨z.pick u.1, BasisTree.mem z u.1, covers_sound hb ha hf h1 hh⟩
      · exact ih us h2 ht hh

/-- Eine erfolgreiche Prüfung bringt alle Zeilen auf Basen des Zielbaums. -/
theorem sound {rs : Code} {z : BasisTree} {fs : List Action} {as : Mark.LineTable}
    {rows : List (List ℕ)} {us : List Ticket} (hb : Bounded rs)
    (ha : GoodActions rs as) (hf : Acts fs as) (hc : check z fs rows us = true) :
    FlagTargets rs rows z.rows :=
  sound_all hb ha hf rows us hc

/-- Die Prüfung aller Ergänzungen liefert die Zielbedingung des Bittests. -/
theorem grow {rs : Code} {z : BasisTree} {fs : List Action} {as : Mark.LineTable}
    {vs : List ℕ} {m : ℕ} {rows dst : List (List ℕ)} {us : List Ticket}
    (hb : Bounded rs) (ha : GoodActions rs as) (hf : Acts fs as)
    (hz : z.rows = dst)
    (hc : check z fs (rows.flatMap (fun bs => growMask vs bs m)) us = true) :
    MaskTargets rs vs m rows dst := by
  subst hz
  have h : FlagTargets rs (rows.flatMap (fun bs => growMask vs bs m)) z.rows :=
    sound hb ha hf hc
  intro p k G _ bs hb hbs
  exact h hb hbs

/-- Hilfsfassung der Verkettung mit ausdrücklichen Listen. -/
theorem check_append_all {z : BasisTree} {fs : List Action}
    {rows₂ : List (List ℕ)} {us₂ : List Ticket}
    (h₂ : check z fs rows₂ us₂ = true) (rows₁ : List (List ℕ)) :
    ∀ us₁ : List Ticket, check z fs rows₁ us₁ = true →
      check z fs (rows₁ ++ rows₂) (us₁ ++ us₂) = true := by
  induction rows₁ with
  | nil =>
    intro us₁ h₁
    cases us₁ with
    | nil => simpa only [List.nil_append] using h₂
    | cons u us₁ => exact (check_nil_cons h₁).elim
  | cons b rows₁ ih =>
    intro us₁ h₁
    cases us₁ with
    | nil => exact (check_cons_nil h₁).elim
    | cons u us₁ =>
      obtain ⟨h3, h4⟩ := check_cons.mp h₁
      rw [List.cons_append, List.cons_append]
      exact check_cons.mpr ⟨h3, ih us₁ h4⟩

/-- Zwei erfolgreich geprüfte Abschnitte dürfen verkettet werden. -/
theorem check_append {z : BasisTree} {fs : List Action}
    {rows₁ rows₂ : List (List ℕ)} {us₁ us₂ : List Ticket}
    (h₁ : check z fs rows₁ us₁ = true) (h₂ : check z fs rows₂ us₂ = true) :
    check z fs (rows₁ ++ rows₂) (us₁ ++ us₂) = true :=
  check_append_all h₂ rows₁ us₁ h₁

/-- Abschnitte mit gemeinsamer Zielliste lassen sich auch dann verbinden,
wenn sie mit verschiedenen Wirkungen geprüft wurden. -/
theorem sound_append {rs : Code} {rows₁ rows₂ dst : List (List ℕ)}
    (h₁ : FlagTargets rs rows₁ dst) (h₂ : FlagTargets rs rows₂ dst) :
    FlagTargets rs (rows₁ ++ rows₂) dst := by
  intro p k G _ bs hbs hh
  rcases List.mem_append.mp hbs with h | h
  · exact h₁ h hh
  · exact h₂ h hh

/-- Dieselbe Verbindung für die Ergänzungen mit dem Bittest. -/
theorem grow_append {rs : Code} {vs : List ℕ} {m : ℕ}
    {rows₁ rows₂ dst : List (List ℕ)}
    (h₁ : MaskTargets rs vs m rows₁ dst) (h₂ : MaskTargets rs vs m rows₂ dst) :
    MaskTargets rs vs m (rows₁ ++ rows₂) dst := by
  refine maskTargets_iff.mpr ?_
  intro bs hbs
  rcases List.mem_append.mp hbs with h | h
  · exact maskTargets_iff.mp h₁ bs h
  · exact maskTargets_iff.mp h₂ bs h

end Gruppen2048.PC.Journey
