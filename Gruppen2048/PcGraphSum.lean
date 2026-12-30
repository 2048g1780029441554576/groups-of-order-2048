module

public import Gruppen2048.PcGraphSet
public import Gruppen2048.PcChildSum

/-!
# Summenformel über Karten und Elterncodes

Die Isomorphietypen mit dem Profil `p ++ [5]` werden nach dem Code ihres
Elternquotienten sortiert. Zu jedem Elterncode gehört eine Liste von Karten,
deren Graphenmengen vereinigt werden. Vereinigungen zu verschiedenen
Elterncodes sind disjunkt, sodass sich die Anzahlen addieren.
-/

@[expose] public section

namespace Gruppen2048.PC.Graph

open Gruppen2048.Binary Plane

/-! ### Disjunktheit bei verschiedenen Elterncodes -/

/-- Karten über unterscheidbaren Elterncodes beschreiben keine gemeinsamen
Isomorphietypen, denn der Elternquotient trüge sonst beide Codes. -/
theorem graphSet_disjoint_parent {p bs cs : List ℕ} {r s : Code} (h : DistinctAt p r s) :
    Disjoint (graphSet p r bs) (graphSet p s cs) := by
  exact labelSet_disjoint (p := p ++ [5])
    (P := fun G _ (q : Param) => HasBasis p 5 G (r,rowBits bs q.val))
    (Q := fun G _ (q : Param) => HasBasis p 5 G (s,rowBits cs q.val))
    (by
      intro G K _ _ q hq e
      exact hq.iso e)
    (by
      intro G _ _ hg x y hx hy
      have hx' : HasBasis p 5 G (r,rowBits bs x.val) := hx
      have hy' : HasBasis p 5 G (s,rowBits cs y.val) := hy
      -- Beide Codes beschreiben denselben Elternquotienten.
      have h1 : HasCode (G ⧸ series G p.length) r := HasBasis.parent hx' hg
      have h2 : HasCode (G ⧸ series G p.length) s := HasBasis.parent hy' hg
      exact h hg.layer_parent h1 h2)

/-! ### Vereinigung der Karten eines Elterncodes -/

/-- Die Isomorphietypen, die durch mindestens eine Karte aus `charts` über dem
Elterncode `rs` beschrieben werden. -/
def UnionFor (p : List ℕ) (rs : Code) (charts : List (List ℕ)) :
    Set {t : T // profile t = p ++ [5]} :=
  {z | ∃ bs ∈ charts, z ∈ graphSet p rs bs}

/-- Ausgeschriebene Zugehörigkeit zur Vereinigung. -/
theorem unionFor_mem {p : List ℕ} {rs : Code} {charts : List (List ℕ)}
    {z : {t : T // profile t = p ++ [5]}} :
    z ∈ UnionFor p rs charts ↔ ∃ bs ∈ charts, z ∈ graphSet p rs bs := by
  exact Iff.rfl

/-- Für paarweise disjunkte endliche Karten ist die Vereinigung endlich, und
ihre Anzahl ist die Summe der Anzahlen der einzelnen Karten. -/
theorem union_count {p : List ℕ} {rs : Code} {charts : List (List ℕ)}
    (hf : ∀ bs ∈ charts, Finite ↥(graphSet p rs bs))
    (hd : charts.Pairwise (fun bs cs => Disjoint (graphSet p rs bs) (graphSet p rs cs))) :
    Finite ↥(UnionFor p rs charts) ∧ Nat.card ↥(UnionFor p rs charts) =
      (charts.map (fun bs => Nat.card ↥(graphSet p rs bs))).sum := by
  have hdis : charts.Pairwise
      (fun bs cs => ∀ z : {t : T // profile t = p ++ [5]},
        z ∈ graphSet p rs bs → z ∈ graphSet p rs cs → False) := by
    refine childSum_pairwise ?_ hd
    intro bs _ cs _ hbc z hz hz'
    have hbc' : Disjoint (graphSet p rs bs) (graphSet p rs cs) := hbc
    exact Set.disjoint_left.mp hbc' hz hz'
  exact childSum_card_list (graphSet p rs) charts hf hdis

/-! ### Disjunktheit und Summenformel über die Elterncodes -/

/-- Vereinigungen zu unterscheidbaren Elterncodes haben keine gemeinsamen
Elemente. -/
theorem unionFor_disjoint {p : List ℕ} {r s : Code} {bss css : List (List ℕ)}
    (h : DistinctAt p r s) {z : {t : T // profile t = p ++ [5]}}
    (hz : z ∈ UnionFor p r bss) (hz' : z ∈ UnionFor p s css) : False := by
  obtain ⟨bs, _, hb⟩ := unionFor_mem.mp hz
  obtain ⟨cs, _, hc⟩ := unionFor_mem.mp hz'
  have hd : Disjoint (graphSet p r bs) (graphSet p s cs) := graphSet_disjoint_parent h
  exact Set.disjoint_left.mp hd hb hc

/-- Überdecken die Karten alle Gruppen der Gestalt `p ++ [5]` und sind die
Elterncodes paarweise unterscheidbar, so ist die Zahl der Isomorphietypen die
Summe der Anzahlen der Vereinigungen über alle Elterncodes. -/
theorem sum_unions {p : List ℕ} {groups : List (Code × List (List ℕ))}
    (ha : (groups.map Prod.fst).Pairwise (DistinctAt p))
    (hf : ∀ q ∈ groups, Finite ↥(UnionFor p q.1 q.2))
    (hc : ∀ (G : Type) [Group G] [Finite G], HasShape G (p ++ [5]) →
      ∃ q ∈ groups, ∃ bs ∈ q.2, ∃ x : Param, HasBasis p 5 G (q.1,rowBits bs x.val)) :
    profileCount (p ++ [5]) = (groups.map fun q => Nat.card ↥(UnionFor p q.1 q.2)).sum := by
  -- Jeder Typ des Profils liegt in einer der Vereinigungen.
  have hcov : ∀ z : {t : T // profile t = p ++ [5]},
      ∃ q ∈ groups, z ∈ UnionFor p q.1 q.2 := by
    intro z
    have hrep : ∃ a : Law 2048, isoType a = z.val := Quotient.exists_rep z.val
    obtain ⟨a, haz⟩ := hrep
    have hz : profile z.val = p ++ [5] := z.property
    have hg : HasShape (Carrier a) (p ++ [5]) := by
      rw [← hz, ← haz]
      exact actual_shape a
    obtain ⟨q, hq, bs, hbs, x, hx⟩ := hc (Carrier a) hg
    have hm : z ∈ graphSet p q.1 bs := (graphSet_mem haz).mpr ⟨x, hx⟩
    exact ⟨q, hq, unionFor_mem.mpr ⟨bs, hbs, hm⟩⟩
  -- Verschiedene Einträge der Liste liefern disjunkte Vereinigungen.
  have hdis : groups.Pairwise
      (fun q w => ∀ z : {t : T // profile t = p ++ [5]},
        z ∈ UnionFor p q.1 q.2 → z ∈ UnionFor p w.1 w.2 → False) := by
    refine childSum_pairwise ?_ (List.pairwise_map.mp ha)
    intro q _ w _ hqw z hz hz'
    have hqw' : DistinctAt p q.1 w.1 := hqw
    exact unionFor_disjoint hqw' hz hz'
  have hcard : Nat.card {z : {t : T // profile t = p ++ [5]} //
      ∃ q ∈ groups, z ∈ UnionFor p q.1 q.2} =
        (groups.map fun q => Nat.card ↥(UnionFor p q.1 q.2)).sum :=
    (childSum_card_list
      (fun q : Code × List (List ℕ) => UnionFor p q.1 q.2) groups hf hdis).2
  -- Wegen der Überdeckung ist die Vereinigung der gesamte Typenraum.
  have e : {t : T // profile t = p ++ [5]} ≃
      {z : {t : T // profile t = p ++ [5]} // ∃ q ∈ groups, z ∈ UnionFor p q.1 q.2} :=
    ⟨fun z => ⟨z, hcov z⟩, fun z => z.val, fun _ => rfl, fun _ => rfl⟩
  have h0 : profileCount (p ++ [5]) =
      Nat.card {z : {t : T // profile t = p ++ [5]} //
        ∃ q ∈ groups, z ∈ UnionFor p q.1 q.2} := Nat.card_congr e
  exact h0.trans hcard

end Gruppen2048.PC.Graph
