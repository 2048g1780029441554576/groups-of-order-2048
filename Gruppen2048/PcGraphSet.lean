module

public import Gruppen2048.PcGraphCount
public import Gruppen2048.PcLabelSet

/-!
# Massenformel für eine einzelne Karte

Im Unterschied zu `GraphData.count` wird hier nicht das volle Profil gezählt,
sondern nur die Menge `graphSet p rs bs` derjenigen Isomorphietypen mit Profil
`p ++ [5]`, die durch einen Graphen der Karte `(rs, bs)` beschrieben werden.
Eine Überdeckung aller Gruppen des Profils wird daher nicht vorausgesetzt.
-/

@[expose] public section

namespace Gruppen2048.PC.Graph

open Gruppen2048.Binary Plane
set_option maxHeartbeats 1500000

/-- Die Isomorphietypen mit Profil `p ++ [5]`, die durch einen Graphen der
Karte `(rs, bs)` beschrieben werden. -/
def graphSet (p : List ℕ) (rs : Code) (bs : List ℕ) : Set {t : T // profile t = p ++ [5]} :=
  labelSet (p ++ [5]) (fun G _ (q : Param) => HasBasis p 5 G (rs,rowBits bs q.val))

/-- Die Zugehörigkeit zu `graphSet` lässt sich an jedem Vertreter ablesen. -/
theorem graphSet_mem {p bs : List ℕ} {rs : Code} {z : {t : T // profile t = p ++ [5]}}
    {a : Law 2048} (h : isoType a = z.val) :
    z ∈ graphSet p rs bs ↔ ∃ q : Param, HasBasis p 5 (Carrier a) (rs,rowBits bs q.val) := by
  exact labelSet_mem (p := p ++ [5])
    (P := fun G _ (q : Param) => HasBasis p 5 G (rs,rowBits bs q.val))
    (by
      intro G K _ _ q h e
      exact h.iso e)
    h

/-- Die Parameter bilden surjektiv auf `graphSet p rs bs` ab. Zwei Parameter
haben genau dann dasselbe Bild, wenn eine endliche Gruppe der passenden Gestalt
durch beide Graphen beschrieben wird. -/
theorem graphSet_surjection {p bs : List ℕ} {rs : Code} {t : Code → ℕ → Bool}
    {gs : Mark.Moves}
    (hc : ∀ q : Param, GoodBasis 5 (viable rs t) (rowBits bs q.val))
    (hr : Ready p t rs) (hm : Mark.Marked p rs gs)
    (hpos : 0 < p.length) (hp : ∀ a ∈ p ++ [5], 0 < a) (ht : (p ++ [5]).sum = 11) :
    ∃ f : Param → ↥(graphSet p rs bs), Function.Surjective f ∧
      ∀ q r : Param, f q = f r ↔ ∃ (G : Type) (_ : Group G) (_ : Finite G),
        HasShape G (p ++ [5]) ∧ HasBasis p 5 G (rs,rowBits bs q.val) ∧
          HasBasis p 5 G (rs,rowBits bs r.val) := by
  -- Der markierte Code wird durch eine Gruppe verwirklicht.
  obtain ⟨H, _, hh, xs, hx⟩ := hm.sound
  -- Jeder Graph beschreibt eine Gruppe der passenden Gestalt.
  have hreal : ∀ q : Param, ∃ (G : Type) (_ : Group G),
      HasShape G (p ++ [5]) ∧ HasBasis p 5 G (rs,rowBits bs q.val) := by
    intro q
    exact (hc q).sound hx hh hr
  exact labelSet_surjection (p ++ [5])
    (fun G _ (q : Param) => HasBasis p 5 G (rs,rowBits bs q.val)) hp ht hreal
    (by
      intro G K _ _ q h e
      exact h.iso e)
    (by
      intro G K _ _ _ _ q hg hK h h'
      exact (hc q).unique hx hh hpos hr hg hK h h')

/-- Eine Karte beschreibt nur endlich viele Isomorphietypen. -/
theorem finite_graphSet {p bs : List ℕ} {rs : Code} {t : Code → ℕ → Bool} {gs : Mark.Moves}
    (hc : ∀ q : Param, GoodBasis 5 (viable rs t) (rowBits bs q.val))
    (hr : Ready p t rs) (hm : Mark.Marked p rs gs)
    (hpos : 0 < p.length) (hp : ∀ a ∈ p ++ [5], 0 < a) (ht : (p ++ [5]).sum = 11) :
    Finite ↥(graphSet p rs bs) := by
  obtain ⟨f, hsurj, _⟩ := graphSet_surjection hc hr hm hpos hp ht
  have hfinX : Finite Param := finite_slice (15 : Fin 16)
  exact Finite.of_surjective f hsurj

/-- Die Summe der Tabelleneinträge ist das Produkt aus der Anzahl der durch die
Karte beschriebenen Isomorphietypen und der Anzahl der Matrizen. -/
theorem count_chart {n : ℕ} {ms : List (List ℕ)} {p bs : List ℕ}
    {rs : Code} {t : Code → ℕ → Bool} {gs : Mark.Moves}
    (hc : ∀ q : Param, GoodBasis 5 (viable rs t) (rowBits bs q.val))
    (hr : Ready p t rs) (hm : Mark.Marked p rs gs)
    (hpos : 0 < p.length) (hp : ∀ a ∈ p ++ [5], 0 < a) (ht : (p ++ [5]).sum = 11)
    (hl : ms.length = n) (hv : ms.all (matrixValid 16) = true)
    (htab : ms.all (rowCheck 16 15) = true)
    (hk : ∀ j, KeepsGraph p rs bs (Plane.family 16 n ms j))
    (hs : ∀ {G : Type} [Group G] [Finite G] {q r : Param}, HasShape G (p ++ [5]) →
      HasBasis p 5 G (rs,rowBits bs q.val) → HasBasis p 5 G (rs,rowBits bs r.val) →
      ∃ σ : Equiv.Perm (Fin n), ∀ j,
        Plane.family 16 n ms j q.val = Plane.family 16 n ms (σ j) r.val) :
    (ms.map (sliceTerm 16 15)).sum = Nat.card ↥(graphSet p rs bs) * n := by
  -- Die Tabelle zählt die Fixvektoren im Schnitt.
  obtain ⟨hrow, hsum⟩ := slice_table (15 : Fin 16) hl hv htab
  -- Die Parameter bilden surjektiv auf die Typen der Karte ab.
  obtain ⟨f, hsurj, hf⟩ := graphSet_surjection hc hr hm hpos hp ht
  -- Quelle und Ziel dieser Abbildung sind endlich.
  have hfinX : Finite Param := finite_slice (15 : Fin 16)
  have hfinY : Finite ↥(graphSet p rs bs) := Finite.of_surjective f hsurj
  -- Die Wirkung erhält die Fasern.
  have hinv : ∀ (j : Fin n) (q : Param),
      f (sliceAct (Plane.family 16 n ms) hrow j q) = f q := by
    intro j q
    obtain ⟨G, hG, hfin, hshape, hq, _⟩ := (hf q q).mp rfl
    have he : (sliceAct (Plane.family 16 n ms) hrow j q).val = Plane.family 16 n ms j q.val :=
      sliceAct_val (Plane.family 16 n ms) hrow j q
    have hact : HasBasis p 5 G
        (rs,rowBits bs (sliceAct (Plane.family 16 n ms) hrow j q).val) :=
      hk j he hq
    exact (hf (sliceAct (Plane.family 16 n ms) hrow j q) q).mpr
      ⟨G, hG, hfin, hshape, hact, hq⟩
  -- Parameter derselben Faser haben bis auf eine Permutation dieselben Bilder.
  have hperm : ∀ q r : Param, f q = f r →
      ∃ σ : Equiv.Perm (Fin n), ∀ j,
        sliceAct (Plane.family 16 n ms) hrow j q =
          sliceAct (Plane.family 16 n ms) hrow (σ j) r := by
    intro q r h
    obtain ⟨G, hG, hfin, hshape, hq, hq'⟩ := (hf q r).mp h
    obtain ⟨σ, hσ⟩ := hs (q := q) (r := r) hshape hq hq'
    refine ⟨σ, fun j => Subtype.ext ?_⟩
    exact ((sliceAct_val (Plane.family 16 n ms) hrow j q).trans (hσ j)).trans
      (sliceAct_val (Plane.family 16 n ms) hrow (σ j) r).symm
  -- Anwendung der Massenformel für Fasern.
  have hmass := mass_of_fibres f hsurj (sliceAct (Plane.family 16 n ms) hrow) hinv hperm
  calc
    (ms.map (sliceTerm 16 15)).sum =
        ∑ j : Fin n, Nat.card {x : Slice (15 : Fin 16) //
          Plane.family 16 n ms j x.val = x.val} := hsum.symm
    _ = ∑ j : Fin n, Nat.card {x : Slice (15 : Fin 16) //
          sliceAct (Plane.family 16 n ms) hrow j x = x} :=
      Finset.sum_congr rfl
        (fun j _ => (card_fixed_sliceAct (Plane.family 16 n ms) hrow j).symm)
    _ = Nat.card ↥(graphSet p rs bs) * Nat.card (Fin n) := hmass
    _ = Nat.card ↥(graphSet p rs bs) * n := by
      rw [Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin]

end Gruppen2048.PC.Graph
