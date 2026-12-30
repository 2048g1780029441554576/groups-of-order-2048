module

public import Gruppen2048.PcGraphWalk
public import Gruppen2048.PcGraphSet

/-!
# Blöcke von Graphenkarten

Ein Block besteht aus einer ausgezeichneten Basis `bs` und einer Liste `L`
weiterer Basen, die zusammen unter allen Zügen der markierten Elterngruppe
abgeschlossen sind. Kein Graph bezüglich einer Basis aus `L` ist zugleich ein
Graph bezüglich `bs`. Daher lassen sich zwei Graphen der Karte `bs`, die
dieselbe Gruppe beschreiben, durch die mitgeführte Familie linearer Abbildungen
vergleichen, und die Massenformel für die Karte `bs` ist anwendbar.
-/

@[expose] public section

namespace Gruppen2048.PC.Graph

open Gruppen2048.Binary Plane

/-- Die nichtleeren Teilsummen der Zeilen eines Graphen bezüglich `bs` liegen
niemals sämtlich unter denen eines Graphen bezüglich `cs`. -/
def Separate (bs cs : List ℕ) : Prop :=
  ∀ x y : Param, ¬ (∀ a ∈ (combos (rowBits bs x.val)).tail,
    a ∈ (combos (rowBits cs y.val)).tail)

/-- Ein Block: Die Basen `bs :: L` sind unter allen Zügen abgeschlossen, alle
ihre Graphen sind gute Basen, und die Basen aus `L` sind von `bs` getrennt. -/
structure Block {n : ℕ} (p : List ℕ) (rs : Code) (t : Code → ℕ → Bool) (gs : Mark.Moves)
    (bs : List ℕ) (L : List (List ℕ)) (A : Fin n → Vec 16 →ₗ[F] Vec 16) : Prop where
  /-- Die Züge permutieren die Familie `A` und führen nicht aus `bs :: L` heraus. -/
  walk : Walk rs (bs::L) gs A
  /-- Jede Basis besteht aus acht Masken. -/
  len : ∀ ds ∈ bs::L, List.length ds = 8
  /-- Die Zeilen jedes Graphen bilden eine gute Basis. -/
  good : ∀ ds ∈ bs::L, ∀ x : Param, GoodBasis 5 (viable rs t) (rowBits ds x.val)
  /-- Die weiteren Basen sind von der ausgezeichneten Basis getrennt. -/
  other : ∀ ds ∈ L, Separate ds bs
  /-- Die ausgezeichnete Basis trägt Graphendaten. -/
  root : ∃ vs, GraphData bs vs
  /-- Die Züge erfassen alle Präsentationen der markierten Elterngruppe. -/
  marked : Mark.Marked p rs gs
  /-- Der Test `t` ist für den Code `rs` zulässig. -/
  ready : Ready p t rs
  /-- Das Profil der Elterngruppe ist nicht leer. -/
  pos : 0 < p.length

variable {n : ℕ} {p bs cs : List ℕ} {L : List (List ℕ)} {A : Fin n → Vec 16 →ₗ[F] Vec 16}
    {rs : Code} {t : Code → ℕ → Bool} {gs : Mark.Moves}

/-- Beschreiben zwei Graphen der ausgezeichneten Karte dieselbe Gruppe, so nimmt
die Familie `A` auf ihren Parametern bis auf eine Permutation der Indizes
dieselben Werte an. -/
theorem Block.same (h : Block p rs t gs bs L A)
    {G : Type} [Group G] [Finite G] {q r : Param} (hg : HasShape G (p ++ [5]))
    (hq : HasBasis p 5 G (rs,rowBits bs q.val)) (hr : HasBasis p 5 G (rs,rowBits bs r.val)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ j, A j q.val = A (σ j) r.val := by
  have hb : bs ∈ bs::L := by simp
  -- Entlang der Züge entsteht ein Graph, dessen Teilsummen bei `r` vorkommen.
  obtain ⟨ds, hds, s, hsub, σ, hσ⟩ :=
    h.walk.compare h.len h.good hb h.marked h.ready h.pos hg hq hr (h.good bs hb r)
  rcases List.mem_cons.mp hds with hd | hmem
  · -- Bei gleicher Basis stimmen die Parameter überein.
    rw [hd] at hsub
    obtain ⟨vs, hv⟩ := h.root
    have e : s = r := hv.eq_of_subset hsub
    refine ⟨σ, fun j => ?_⟩
    rw [← e]
    exact hσ j
  · -- Eine andere Basis ist durch die Trennung ausgeschlossen.
    exact absurd hsub (h.other ds hmem s r)

/-- Ist jede Basis des Blocks von `cs` getrennt, so beschreiben die Karten `bs`
und `cs` disjunkte Mengen von Isomorphietypen. -/
theorem Block.disjoint (h : Block p rs t gs bs L A)
    (hd : ∀ ds ∈ bs::L, Separate ds cs)
    (hc : ∀ y : Param, GoodBasis 5 (viable rs t) (rowBits cs y.val)) :
    Disjoint (graphSet p rs bs) (graphSet p rs cs) := by
  have hb : bs ∈ bs::L := by simp
  -- Keine Gruppe wird durch Graphen beider Karten beschrieben.
  have key : ∀ (G : Type) [Group G] [Finite G], HasShape G (p ++ [5]) →
      ∀ q r : Param, HasBasis p 5 G (rs,rowBits bs q.val) →
        HasBasis p 5 G (rs,rowBits cs r.val) → False := by
    intro G _ _ hg q r hq hr
    obtain ⟨ds, hds, s, hsub, _⟩ :=
      h.walk.compare h.len h.good hb h.marked h.ready h.pos hg hq hr (hc r)
    exact hd ds hds s r hsub
  exact labelSet_disjoint (p := p ++ [5])
    (P := fun G _ (q : Param) => HasBasis p 5 G (rs,rowBits bs q.val))
    (Q := fun G _ (q : Param) => HasBasis p 5 G (rs,rowBits cs q.val))
    (by
      intro G K _ _ q hq e
      exact hq.iso e)
    (by
      intro G _ _ hg q r hq hr
      exact key G hg q r hq hr)

/-- Massenformel für einen Block: Die Summe der Tabelleneinträge ist das Produkt
aus der Anzahl der durch die Karte `bs` beschriebenen Isomorphietypen und der
Anzahl der Matrizen. -/
theorem Block.count {ms : List (List ℕ)} (h : Block p rs t gs bs L (Plane.family 16 n ms))
    (hp : ∀ a ∈ p ++ [5], 0 < a) (ht : (p ++ [5]).sum = 11)
    (hl : ms.length = n) (hv : ms.all (matrixValid 16) = true)
    (htab : ms.all (rowCheck 16 15) = true)
    (hk : ∀ j, KeepsGraph p rs bs (Plane.family 16 n ms j)) :
    (ms.map (sliceTerm 16 15)).sum = Nat.card ↥(graphSet p rs bs) * n := by
  have hb : bs ∈ bs::L := by simp
  exact count_chart (h.good bs hb) h.ready h.marked h.pos hp ht hl hv htab hk
    (by
      intro G _ _ q r hg hq hr
      exact h.same hg hq hr)

end Gruppen2048.PC.Graph
