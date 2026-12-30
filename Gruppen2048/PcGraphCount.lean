module

public import Gruppen2048.PcGraphSame
public import Gruppen2048.PcSliceCount
public import Gruppen2048.PcLabelMap

/-!
# Massenformel für Graphen

Jede Gruppe mit dem Profil `p ++ [5]`, deren Elternquotient den Code `rs`
besitzt, wird durch einen Graphen beschrieben. Eine Familie linearer
Abbildungen, welche die beschriebenen Gruppen erhält und von den Zügen nur
permutiert wird, wirkt auf dem Schnitt der Parameter. Die Massenformel für
Fasern liefert dann die Anzahl der Isomorphietypen aus einer Tabelle von
Bitmatrizen.
-/

@[expose] public section

namespace Gruppen2048.PC.Graph

open Gruppen2048.Binary Plane
set_option maxHeartbeats 1500000

/-- Die Summe der Tabelleneinträge ist das Produkt aus der Anzahl der
Isomorphietypen mit Profil `p ++ [5]` und der Anzahl der Matrizen. -/
theorem GraphData.count {n : ℕ} {ms : List (List ℕ)} {p bs : List ℕ}
    {rs : Code} {t : Code → ℕ → Bool} {gs : Mark.Moves}
    (hc : GraphData bs (viable rs t)) (hr : Ready p t rs) (hm : Mark.Marked p rs gs)
    (hpos : 0 < p.length) (hp : ∀ a ∈ p ++ [5], 0 < a) (ht : (p ++ [5]).sum = 11)
    (hpar : ∀ (G : Type) [Group G] [Finite G], HasShape G (p ++ [5]) →
      HasCode (G ⧸ series G p.length) rs)
    (hl : ms.length = n) (hv : ms.all (matrixValid 16) = true)
    (htab : ms.all (rowCheck 16 15) = true)
    (hk : ∀ j, KeepsGraph p rs bs (Plane.family 16 n ms j))
    (hs : Steps rs bs gs (Plane.family 16 n ms)) :
    (ms.map (sliceTerm 16 15)).sum = profileCount (p ++ [5]) * n := by
  -- Die Tabelle zählt die Fixvektoren im Schnitt.
  obtain ⟨hrow, hsum⟩ := slice_table (15 : Fin 16) hl hv htab
  -- Der markierte Code wird durch eine Gruppe verwirklicht.
  obtain ⟨H, _, hh, xs, hx⟩ := hm.sound
  -- Jede Gruppe der passenden Gestalt wird durch einen Graphen beschrieben.
  have hcover : ∀ (G : Type) [Group G] [Finite G], HasShape G (p ++ [5]) →
      ∃ q : Param, HasBasis p 5 G (rs,rowBits bs q.val) := by
    intro G _ _ hg
    exact hc.candidates hg hpos hr (hpar G hg)
  -- Jeder Graph beschreibt eine Gruppe der passenden Gestalt.
  have hreal : ∀ q : Param, ∃ (G : Type) (_ : Group G),
      HasShape G (p ++ [5]) ∧ HasBasis p 5 G (rs,rowBits bs q.val) := by
    intro q
    exact (hc.good q).sound hx hh hr
  -- Die Parameter bilden surjektiv auf die Isomorphietypen ab.
  obtain ⟨f, hsurj, hf⟩ := label_surjection (p ++ [5])
    (fun G _ (q : Param) => HasBasis p 5 G (rs,rowBits bs q.val)) hp ht hcover hreal
    (by
      intro G K _ _ q h e
      exact h.iso e)
    (by
      intro G K _ _ _ _ q hg hK h h'
      exact (hc.good q).unique hx hh hpos hr hg hK h h')
  -- Quelle und Ziel dieser Abbildung sind endlich.
  have hfinX : Finite Param := finite_slice (15 : Fin 16)
  have hfinY := Finite.of_surjective f hsurj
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
    obtain ⟨σ, hσ⟩ := hs.same hc hm hr hpos hshape hq hq'
    exact ⟨σ, fun j => Subtype.ext (hσ j)⟩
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
    _ = profileCount (p ++ [5]) * Nat.card (Fin n) := hmass
    _ = profileCount (p ++ [5]) * n := by
      rw [Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin]

end Gruppen2048.PC.Graph
