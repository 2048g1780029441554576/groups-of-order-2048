module

public import Gruppen2048.PcBasisCover

/-!
# Abdeckung durch Aufteilung nach vermiedenen Masken

Ein Unterraum der Dimension k hat genau 2ᵏ − 1 nichtleere Summen. Aus
einer Liste von mindestens 2ᵏ verschiedenen Pivotmasken fehlt daher
stets eine. Nach dem Streichen dieser Maske bleibt eine kleinere Liste
zulässiger Masken, für die eine eigene Färbung angegeben werden darf.

Die Färbung liefert eine Auswahl von Masken des Unterraums. Diese muss
nicht unabhängig sein: Es genügt, dass ihre Kombinationen alle Einträge
einer Zeile enthalten und diese Einträge von Null verschieden sind.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Jeder Eintrag der Zeile ist ungleich Null und liegt in `zs`. -/
def splitRow (zs bs : List ℕ) : Bool :=
  bs.all (fun x => x != 0 && zs.contains x)

/-- Prüfung einer einzelnen Färbung: Jede mögliche Auswahl erzeugt
alle Einträge mindestens einer Zeile. -/
def splitPart (k : ℕ) (vs : List ℕ) (p : Palette) (rows : List (List ℕ)) : Bool :=
  p.check k vs &&
  (p.choices k vs).all (fun ys => rows.any (fun bs => splitRow (combos ys).tail bs))

/-- Das gesamte Zertifikat: Die Pivotmasken sind verschieden, es gibt
genügend viele, und nach dem Streichen jeder Pivotmaske besteht die
zugehörige Färbung die Prüfung. -/
def splitCheck (k : ℕ) (vs : List ℕ) (ps : List (ℕ × Palette))
    (rows : List (List ℕ)) : Bool :=
  decide ((ps.map Prod.fst).Nodup) &&
  decide (2 ^ k ≤ ps.length) &&
  ps.all (fun q => splitPart k (vs.filter (· != q.1)) q.2 rows)

/-- Eine Liste ohne Wiederholung ist höchstens so lang wie jede Liste,
die alle ihre Einträge enthält. -/
theorem split_length_le {xs ys : List ℕ} (hn : xs.Nodup) (hs : ∀ x ∈ xs, x ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    obtain ⟨ha,hn'⟩ := List.nodup_cons.mp hn
    have hm : a ∈ ys := hs a List.mem_cons_self
    have hi : xs.length ≤ (ys.erase a).length := by
      apply ih hn'
      intro x hx
      have hne : x ≠ a := by
        intro he
        subst he
        exact ha hx
      exact (List.mem_erase_of_ne hne).mpr (hs x (List.mem_cons_of_mem _ hx))
    have hp : 0 < ys.length := List.length_pos_of_mem hm
    rw [List.length_erase_of_mem hm] at hi
    rw [List.length_cons]
    omega

variable {k : ℕ}

/-- Unter mindestens 2ᵏ verschiedenen Masken liegt eine außerhalb
des Unterraums. Unabhängigkeit der Erzeuger wird nicht benötigt. -/
theorem exists_pivot_not_mem {l : List ℕ} (hn : l.Nodup) (hl : 2 ^ k ≤ l.length)
    (b : Fin k → ℕ) : ∃ a ∈ l, a ∉ maskLines b := by
  apply Classical.byContradiction
  intro h
  have hs : ∀ a ∈ l, a ∈ maskLines b := fun a ha =>
    Classical.byContradiction fun hb => h ⟨a,ha,hb⟩
  have hi := split_length_le hn hs
  have hm := maskLines_length b
  omega

/-- Liegt eine Auswahl im Unterraum, so auch jede von ihr erfasste Zeile. -/
theorem splitRow_sound {b : Fin k → ℕ} {ys bs : List ℕ}
    (h : splitRow (combos ys).tail bs = true) (hs : ∀ y ∈ ys, y ∈ maskLines b) :
    ∀ x ∈ bs, x ∈ maskLines b := by
  intro x hx
  rw [splitRow] at h
  have hc := List.all_eq_true.mp h x hx
  simp only [Bool.and_eq_true, bne_iff_ne, List.contains_iff_mem] at hc
  obtain ⟨hz,ht⟩ := hc
  have hm := combos_subset (t := (List.finRange k).map b) hs x (List.mem_of_mem_tail ht)
  rw [combos_eq_zero_cons_tail, List.mem_cons] at hm
  exact hm.resolve_left hz

/-- Schon eine einzelne geprüfte Färbung ergibt eine Abdeckung. -/
theorem splitPart_sound {vs : List ℕ} {p : Palette} {rows : List (List ℕ)}
    (h : splitPart k vs p rows = true) : BasisCover k vs rows := by
  intro b hz hs
  rw [splitPart, Bool.and_eq_true] at h
  obtain ⟨hc,ha⟩ := h
  obtain ⟨ys,hy,hm⟩ := Palette.cover hc b hz hs
  obtain ⟨bs,hb,hr⟩ := List.any_eq_true.mp (List.all_eq_true.mp ha ys hy)
  exact ⟨bs,hb,splitRow_sound hr hm⟩

/-- Weniger zulässige Masken und mehr Zeilen erhalten die Abdeckung. -/
theorem BasisCover.mono {vs ws : List ℕ} {rows rows' : List (List ℕ)}
    (h : BasisCover k vs rows) (hv : ∀ a ∈ ws, a ∈ vs)
    (hr : ∀ ys ∈ rows, ys ∈ rows') : BasisCover k ws rows' := by
  intro b hz hs
  obtain ⟨ys,hy,hm⟩ := h b hz (fun a ha => hv a (hs a ha))
  exact ⟨ys,hr ys hy,hm⟩

/-- Das Aufteilungsprinzip: Es genügt, die Abdeckung jeweils nach dem
Streichen einer Maske aus einer hinreichend langen Liste zu zeigen. -/
theorem BasisCover.of_pivots {vs l : List ℕ} {rows : List (List ℕ)}
    (hn : l.Nodup) (hl : 2 ^ k ≤ l.length)
    (h : ∀ a ∈ l, BasisCover k (vs.filter (· != a)) rows) : BasisCover k vs rows := by
  intro b hz hs
  obtain ⟨a,ha,hb⟩ := exists_pivot_not_mem hn hl b
  refine h a ha b hz ?_
  intro x hx
  have hne : x ≠ a := by
    intro he
    subst he
    exact hb hx
  exact List.mem_filter.mpr ⟨hs x hx,bne_iff_ne.mpr hne⟩

/-- Korrektheit des Zertifikats. -/
theorem splitCheck_sound {vs : List ℕ} {ps : List (ℕ × Palette)}
    {rows : List (List ℕ)} (h : splitCheck k vs ps rows = true) :
    BasisCover k vs rows := by
  rw [splitCheck, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hn,hl⟩,ha⟩ := h
  have hn' : (ps.map Prod.fst).Nodup := of_decide_eq_true hn
  have hl' : 2 ^ k ≤ (ps.map Prod.fst).length := by
    rw [List.length_map]
    exact of_decide_eq_true hl
  refine BasisCover.of_pivots hn' hl' ?_
  intro a hm
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
  exact splitPart_sound (List.all_eq_true.mp ha q hq)

end Gruppen2048.PC
