module

public import Gruppen2048.PcGreedyDefs

/-!
# Zusammensetzen geprüfter Teilschritte der geordneten Basisaufzählung

Ein Zertifikat `GreedyStep vs src dst` besagt, dass die Erweiterung aller
Präfixe aus `src` genau die Liste `dst` liefert. Solche Zertifikate lassen
sich aneinanderhängen und zu einer Aussage über `greedyBases` verbinden.

Für streng fallende Präfixe genügt beim Ergänzen der Vergleich mit dem
Kopfelement. Dies liefert die schnellere Variante `growFastHead`.
-/

@[expose] public section

namespace Gruppen2048.PC

variable {vs bs : List ℕ} {a b c d src dst : List (List ℕ)} {n : ℕ}

/-- Zertifikat für einen Teilschritt: Die Erweiterungen von `src` sind `dst`. -/
def GreedyStep (vs : List ℕ) (src dst : List (List ℕ)) : Prop :=
  src.flatMap (growGreedy vs) = dst

/-- Zwei Teilschritte lassen sich aneinanderhängen. -/
theorem GreedyStep.append (ha : GreedyStep vs a b) (hc : GreedyStep vs c d) :
    GreedyStep vs (a ++ c) (b ++ d) := by
  unfold GreedyStep at ha hc ⊢
  rw [List.flatMap_append, ha, hc]

/-- Ein vollständiger Schritt führt von der Stufe `n` zur Stufe `n + 1`. -/
theorem GreedyStep.next (hs : GreedyStep vs src dst) (h : greedyBases vs n = src) :
    greedyBases vs (n+1) = dst := by
  change (greedyBases vs n).flatMap (growGreedy vs) = dst
  rw [h]
  exact hs

/-- Schnelle Erweiterung: Statt aller Einträge des Präfixes wird nur das
Kopfelement verglichen. Die XOR-Tests bleiben unverändert. -/
def growFastHead (vs : List ℕ) (bs : List ℕ) : List (List ℕ) :=
  match bs with
  | [] => vs.map (fun x => [x])
  | x :: xs => (vs.filter fun a => decide (x < a) &&
      ((combos (x :: xs)).tail.all fun t => decide (a < (a ^^^ t)))).map
        fun a => a :: x :: xs

/-- Bei einem streng fallenden Präfix ist der Vergleich mit allen Einträgen
gleichwertig zum Vergleich mit dem Kopfelement. -/
theorem all_lt_eq_head_lt {x : ℕ} {xs : List ℕ}
    (h : (x :: xs).Pairwise (· > ·)) (y : ℕ) :
    ((x :: xs).all fun z => decide (z < y)) = decide (x < y) := by
  have hx : ∀ z ∈ xs, z < x := fun z hz => (List.pairwise_cons.1 h).1 z hz
  by_cases hxy : x < y
  · have hall : ∀ z ∈ x :: xs, decide (z < y) = true := by
      intro z hz
      apply decide_eq_true
      rcases List.mem_cons.1 hz with hzx | hz'
      · rw [hzx]
        exact hxy
      · exact Nat.lt_trans (hx z hz') hxy
    exact (List.all_eq_true.2 hall).trans (decide_eq_true hxy).symm
  · simp [hxy]

/-- Auf streng fallenden Präfixen stimmen beide Erweiterungen überein. -/
theorem growGreedy_eq_fast (h : bs.Pairwise (· > ·)) :
    growGreedy vs bs = growFastHead vs bs := by
  cases bs with
  | nil =>
    -- Beim leeren Präfix sind alle Tests leer.
    have h0 : (combos []).tail = [] := by
      first
        | rfl
        | simp [combos]
    have hf : (vs.filter fun y => (([] : List ℕ).all fun z => decide (z < y)) &&
        ((combos []).tail.all fun t => decide (y < (y ^^^ t)))) = vs := by
      apply List.filter_eq_self.2
      intro y _
      first
        | rfl
        | simp [h0]
    exact congrArg (List.map fun y => [y]) hf
  | cons x xs =>
    have hf : (vs.filter fun y => ((x :: xs).all fun z => decide (z < y)) &&
        ((combos (x :: xs)).tail.all fun t => decide (y < (y ^^^ t)))) =
        (vs.filter fun y => decide (x < y) &&
          ((combos (x :: xs)).tail.all fun t => decide (y < (y ^^^ t)))) := by
      apply List.filter_congr
      intro y _
      exact congrArg
        (fun e : Bool => e &&
          ((combos (x :: xs)).tail.all fun t => decide (y < (y ^^^ t))))
        (all_lt_eq_head_lt h y)
    exact congrArg (List.map fun y => y :: x :: xs) hf

/-- Listenfassung: Sind alle Präfixe streng fallend, so darf überall die
schnelle Erweiterung verwendet werden. -/
theorem flatMap_growGreedy_eq_fast (h : ∀ cs ∈ src, cs.Pairwise (· > ·)) :
    src.flatMap (growGreedy vs) = src.flatMap (growFastHead vs) := by
  induction src with
  | nil => rfl
  | cons cs l ih =>
    have h1 : cs.Pairwise (· > ·) := h cs (List.mem_cons.2 (Or.inl rfl))
    have h2 : ∀ es ∈ l, es.Pairwise (· > ·) :=
      fun es hes => h es (List.mem_cons.2 (Or.inr hes))
    rw [List.flatMap_cons, List.flatMap_cons, growGreedy_eq_fast h1, ih h2]

/-- Schnelles Zertifikat: Die Ordnung der Präfixe wird durch `decide` geprüft,
die Erweiterung wird mit `growFastHead` berechnet. -/
theorem GreedyStep.fast
    (hp : (src.all fun cs => decide (cs.Pairwise (· > ·))) = true)
    (h : src.flatMap (growFastHead vs) = dst) :
    GreedyStep vs src dst := by
  have hs : ∀ cs ∈ src, cs.Pairwise (· > ·) := by
    intro cs hcs
    exact of_decide_eq_true (List.all_eq_true.1 hp cs hcs)
  unfold GreedyStep
  rw [flatMap_growGreedy_eq_fast hs]
  exact h

end Gruppen2048.PC
