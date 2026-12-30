module

public import Gruppen2048.PcGreedyDefs

/-!
# Gierig erzeugte Basen sind gut

Die Aufzählung `greedyBases vs k` verlängert Basen schrittweise um einen
neuen größten Vektor, der in seiner Nebenklasse minimal ist. Ist die Liste
`vs` abseits der Null unter XOR abgeschlossen, so liegen alle nichtleeren
Teilsummen einer erzeugten Liste in `vs`. Jede erzeugte Liste ist also
eine gute Basis. Der Abschluss von `vs` lässt sich mit `greedyClosed`
ausführbar prüfen.

Hinweis: `GoodBasis` und die Lemmata über `combos` müssen über
`Gruppen2048.PcGreedyDefs` transitiv sichtbar sein; andernfalls sind die
definierenden Module zusätzlich zu importieren.
-/

@[expose] public section

namespace Gruppen2048.PC

/-! ## Rekursionsgleichungen und Mitgliedschaft -/

/-- In der Stufe null gibt es nur die leere Basis. -/
theorem greedyBases_zero (vs : List ℕ) : greedyBases vs 0 = [[]] :=
  rfl

/-- Jede weitere Stufe verlängert alle Basen der vorigen Stufe. -/
theorem greedyBases_succ (vs : List ℕ) (k : ℕ) :
    greedyBases vs (k + 1) = (greedyBases vs k).flatMap (growGreedy vs) :=
  rfl

/-- Beschreibung der Verlängerungen: Der neue Vektor liegt in `vs`, ist
größer als alle alten Vektoren und minimal in seiner Nebenklasse. -/
theorem mem_growGreedy {vs bs cs : List ℕ} :
    cs ∈ growGreedy vs bs ↔
      ∃ a, a ∈ vs ∧ (∀ b ∈ bs, b < a) ∧
        (∀ x ∈ (combos bs).tail, a < (a ^^^ x)) ∧ a :: bs = cs := by
  unfold growGreedy
  simp only [List.mem_map, List.mem_filter, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ⟨ha, hb, hm⟩, he⟩
    exact ⟨a, ha, hb, hm, he⟩
  · rintro ⟨a, ha, hb, hm, he⟩
    exact ⟨a, ⟨ha, hb, hm⟩, he⟩

/-- Eine Kombination ist die Null oder eine nichtleere Teilsumme. -/
theorem greedy_eq_zero_or_mem_tail {l : List ℕ} {x : ℕ} (hx : x ∈ combos l) :
    x = 0 ∨ x ∈ (combos l).tail := by
  obtain ⟨ys, h⟩ := exists_combos_eq_zero_cons l
  rw [h] at hx ⊢
  exact List.mem_cons.mp hx

/-! ## Der Erweiterungsschritt -/

/-- Die leere Liste ist eine gute Basis der Länge null. -/
theorem greedy_goodBasis_nil (vs : List ℕ) : GoodBasis 0 vs [] := by
  refine ⟨rfl, ?_⟩
  intro a ha
  have h : a ∈ ([] : List ℕ) := ha
  cases h

/-- Ein in seiner Nebenklasse minimaler Vektor aus `vs` verlängert eine
gute Basis wieder zu einer guten Basis. -/
theorem greedy_goodBasis_cons {vs bs : List ℕ} {k a : ℕ}
    (hx : ∀ a ∈ vs, ∀ b ∈ vs, a ≠ b → (a ^^^ b) ∈ vs)
    (hb : GoodBasis k vs bs) (ha : a ∈ vs)
    (hm : ∀ x ∈ (combos bs).tail, a < (a ^^^ x)) :
    GoodBasis (k + 1) vs (a :: bs) := by
  refine ⟨by rw [List.length_cons, hb.1], ?_⟩
  intro y hy
  rw [tail_combos_cons_eq_append, List.mem_append] at hy
  rcases hy with hy | hy
  · -- Alte Teilsummen liegen nach Voraussetzung in `vs`.
    exact hb.2 y hy
  · obtain ⟨x, hxc, he⟩ := List.mem_map.mp hy
    have hy' : y = a ^^^ x := he.symm
    rw [hy']
    rcases greedy_eq_zero_or_mem_tail hxc with h0 | hxt
    · -- Die leere Teilsumme liefert den neuen Vektor selbst.
      rw [h0, Nat.xor_zero]
      exact ha
    · -- Aus `a < a ^^^ x` folgt `a ≠ x`, denn `x ^^^ x = 0`.
      have hlt := hm x hxt
      have hne : a ≠ x := by
        intro hax
        rw [hax, Nat.xor_self] at hlt
        exact Nat.not_lt_zero _ hlt
      exact hx a ha x (hb.2 x hxt) hne

/-! ## Korrektheit der Aufzählung -/

/-- Ist `vs` abseits der Null unter XOR abgeschlossen, so ist jede
gierig erzeugte Liste eine gute Basis. -/
theorem greedyBases_good {vs bs : List ℕ} {k : ℕ} (hz : 0 ∉ vs)
    (hx : ∀ a ∈ vs, ∀ b ∈ vs, a ≠ b → (a ^^^ b) ∈ vs)
    (h : bs ∈ greedyBases vs k) : GoodBasis k vs bs := by
  -- Die Voraussetzung `hz` wird für diese Richtung nicht benötigt.
  have _hz := hz
  induction k generalizing bs with
  | zero =>
    rw [greedyBases_zero, List.mem_singleton] at h
    rw [h]
    exact greedy_goodBasis_nil vs
  | succ k ih =>
    rw [greedyBases_succ, List.mem_flatMap] at h
    obtain ⟨cs, hcs, hg⟩ := h
    obtain ⟨a, ha, _, hm, he⟩ := mem_growGreedy.mp hg
    rw [← he]
    exact greedy_goodBasis_cons hx (ih hcs) ha hm

/-- Keine nichtleere Teilsumme einer erzeugten Basis ist null. Die
erzeugten Basen sind also linear unabhängig. -/
theorem greedyBases_zero_notMem_tail {vs bs : List ℕ} {k : ℕ} (hz : 0 ∉ vs)
    (hx : ∀ a ∈ vs, ∀ b ∈ vs, a ≠ b → (a ^^^ b) ∈ vs)
    (h : bs ∈ greedyBases vs k) : 0 ∉ (combos bs).tail :=
  fun h0 => hz ((greedyBases_good hz hx h).2 0 h0)

/-- Erzeugte Basen sind streng absteigend sortiert. Dies gilt ohne
Voraussetzung an `vs`. -/
theorem greedyBases_pairwise {vs bs : List ℕ} {k : ℕ}
    (h : bs ∈ greedyBases vs k) : bs.Pairwise (fun a b => b < a) := by
  induction k generalizing bs with
  | zero =>
    rw [greedyBases_zero, List.mem_singleton] at h
    rw [h]
    exact List.Pairwise.nil
  | succ k ih =>
    rw [greedyBases_succ, List.mem_flatMap] at h
    obtain ⟨cs, hcs, hg⟩ := h
    obtain ⟨a, _, hlt, _, he⟩ := mem_growGreedy.mp hg
    rw [← he]
    exact List.pairwise_cons.mpr ⟨hlt, ih hcs⟩

/-! ## Ausführbarer Test des Abschlusses -/

/-- Test, ob `vs` die Null nicht enthält und die XOR-Summe je zweier
verschiedener Einträge wieder in `vs` liegt. -/
def greedyClosed (vs : List ℕ) : Bool :=
  !(vs.contains 0) &&
    vs.all (fun a => vs.all fun b => a == b || vs.contains (a ^^^ b))

/-- Ein erfolgreicher Test schließt die Null aus. -/
theorem greedyClosed_zero_notMem {vs : List ℕ} (hc : greedyClosed vs = true) :
    0 ∉ vs := by
  unfold greedyClosed at hc
  rw [Bool.and_eq_true] at hc
  have h0 := hc.1
  intro hm
  have h1 : vs.contains 0 = true := by simpa using hm
  rw [h1] at h0
  exact absurd h0 (by decide)

/-- Ein erfolgreicher Test liefert den Abschluss unter XOR. -/
theorem greedyClosed_xor_mem {vs : List ℕ} (hc : greedyClosed vs = true) :
    ∀ a ∈ vs, ∀ b ∈ vs, a ≠ b → (a ^^^ b) ∈ vs := by
  unfold greedyClosed at hc
  rw [Bool.and_eq_true] at hc
  intro a ha b hb hne
  have h1 : (vs.all fun b => a == b || vs.contains (a ^^^ b)) = true :=
    List.all_eq_true.mp hc.2 a ha
  have h2 : (a == b || vs.contains (a ^^^ b)) = true :=
    List.all_eq_true.mp h1 b hb
  rw [Bool.or_eq_true] at h2
  rcases h2 with he | hm
  · exact absurd (eq_of_beq he) hne
  · simpa using hm

/-- Nach erfolgreichem Test ist jede erzeugte Liste eine gute Basis. -/
theorem greedyChecked_good {vs bs : List ℕ} {k : ℕ}
    (hc : greedyClosed vs = true) (h : bs ∈ greedyBases vs k) :
    GoodBasis k vs bs :=
  greedyBases_good (greedyClosed_zero_notMem hc) (greedyClosed_xor_mem hc) h

end Gruppen2048.PC
