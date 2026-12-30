module

public import Gruppen2048.PcPivotWord
public import Gruppen2048.PcPivotTrace
public import Gruppen2048.PcMarkStage

/-!
# Vollständigkeit der Züge aus einer Pivottabelle

Zu jeder Stelle `i` und jedem möglichen Bitwort `v` mit
`2 ^ i ≤ v < 2 ^ rs.length` enthält die Tabelle eine Zugfolge, deren
Substitution die ersten `i` Erzeuger festhält und den Erzeuger an der Stelle
`i` durch das Wort `v` ersetzt. Damit lässt sich jede Präsentation Stelle für
Stelle in jede andere Präsentation desselben Codes überführen. Eine Aufzählung
der Automorphismengruppe ist dafür nicht nötig.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark


/-- Eine Zeile `(i, v, steps, pre)` enthält die Stelle, das Pivotwort, die
Zugfolge und die Urbilder der Erzeuger unter der Substitution. -/
abbrev PivotTable := List (ℕ × ℕ × List ℕ × Images)

/-- Die Substitution `a` hält die ersten `i` Erzeuger fest, hat an der Stelle
`i` den Eintrag `v` und ist mit den Urbildern `pre` umkehrbar. -/
def pivotValid (rs : Code) (i v : ℕ) (a pre : Images) : Bool :=
  (a.take (i + 1) == ident i ++ [v]) && quickMap rs rs a pre

/-- Die Zeile gehört zum Paar `(i, v)` und besteht die Prüfung. Die Schlüssel
werden zuerst verglichen, damit unpassende Zeilen sofort ausscheiden. -/
def rowCheck (rs : Code) (gs : Moves) (i v : ℕ)
    (r : ℕ × ℕ × List ℕ × Images) : Bool :=
  (r.1 == i && r.2.1 == v) &&
    pivotValid rs i v (pivotWord rs gs r.2.2.1) r.2.2.2

/-- Jedes Paar `(i, v)` mit `i < rs.length` und `2 ^ i ≤ v < 2 ^ rs.length`
wird durch eine gültige Zeile der Tabelle bezeugt. -/
def pivotCheck (rs : Code) (gs : Moves) (table : PivotTable) : Bool :=
  (List.range rs.length).all fun i =>
    (List.range (2 ^ rs.length)).all fun v =>
      decide (v < 2 ^ i) || table.any (rowCheck rs gs i v)

variable {rs : Code} {gs : Moves} {table : PivotTable}

/-- Eine geprüfte Tabelle liefert zu jedem zulässigen Paar eine Zugfolge mit
dem verlangten Anfangsstück und bestandener Abbildungsprüfung. -/
theorem pivotCheck_row (hc : pivotCheck rs gs table = true) {i v : ℕ}
    (hi : i < rs.length) (hl : 2 ^ i ≤ v) (hv : v < 2 ^ rs.length) :
    ∃ (steps : List ℕ) (pre : Images),
      (pivotWord rs gs steps).take (i + 1) = ident i ++ [v] ∧
        quickMap rs rs (pivotWord rs gs steps) pre = true := by
  unfold pivotCheck at hc
  have h1 := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  have h2 := List.all_eq_true.mp h1 v (List.mem_range.mpr hv)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
  rcases h2 with h2 | h2
  · exact absurd h2 (Nat.not_lt.mpr hl)
  · obtain ⟨r, _, hr⟩ := List.any_eq_true.mp h2
    simp only [rowCheck, pivotValid, Bool.and_eq_true, beq_iff_eq] at hr
    obtain ⟨_, ha, hq⟩ := hr
    exact ⟨r.2.2.1, r.2.2.2, ha, hq⟩

/-- Von `xs` aus ist für jedes `i` eine Präsentation erreichbar, die mit `ys`
in den ersten `i` Erzeugern übereinstimmt. -/
theorem reachPrefix {G : Type} [inst : Group G] {xs ys : List G}
    (hb : Bounded rs) (hc : pivotCheck rs gs table = true)
    (hx : Presents rs xs) (hy : Presents rs ys) (i : ℕ) :
    i ≤ rs.length →
      ∃ zs : List G, Presents rs zs ∧ Reach gs xs zs ∧ zs.take i = ys.take i := by
  induction i with
  | zero =>
    intro _
    exact ⟨xs, hx, Reach.refl, by simp⟩
  | succ i ih =>
    intro hi
    have hi' : i < rs.length := by omega
    obtain ⟨zs, hz, hr, he⟩ := ih (Nat.le_of_lt hi')
    -- Der nächste Erzeuger von `ys` ist ein Wort in den Erzeugern `zs`
    obtain ⟨v, hl, hv, hw⟩ := nextPivot hz hy hi' he
    obtain ⟨steps, pre, ha, hq⟩ := pivotCheck_row hc hi' hl hv
    -- Die zugehörige Substitution erhält Präsentationen
    have hreal : Realizes rs := ⟨G, inst, zs, hz⟩
    obtain ⟨hm, hcov⟩ := quickMap_sound hreal hb hq
    exact ⟨substW zs (pivotWord rs gs steps),
      presents_substW hz rfl hm hcov,
      Reach.trans hr (pivotReach hz gs steps),
      pivotAgreement hz hy hi' he hw ha⟩

/-- Besteht die Pivottabelle die Prüfung, so verbinden die Züge `gs` je zwei
Präsentationen des Codes `rs`. -/
theorem fullOfPivots {rs : Code} {gs : Moves} {table : PivotTable}
    (hb : Bounded rs) (hc : pivotCheck rs gs table = true) : Full rs gs := by
  intro G _ xs ys hx hy
  obtain ⟨zs, hz, hr, he⟩ := reachPrefix hb hc hx hy rs.length (Nat.le_refl _)
  have hzl := hz.rels.length
  have hyl := hy.rels.length
  -- Auf voller Länge ist das Anfangsstück bereits die ganze Liste
  have hzs : zs.take rs.length = zs := List.take_of_length_le (by omega)
  have hys : ys.take rs.length = ys := List.take_of_length_le (by omega)
  rw [hzs, hys] at he
  rw [← he]
  exact hr

end Gruppen2048.PC.Mark
