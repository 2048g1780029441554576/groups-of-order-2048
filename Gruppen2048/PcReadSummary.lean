module

public import Gruppen2048.PcReadTree
public import Gruppen2048.PcReadRoute
public import Gruppen2048.PcReadRight
public import Gruppen2048.PcSpaceQuadValue

/-! Lokale Rangrechnungen, Gültigkeit und Suchindex werden blockweise
nachgewiesen. Beim Zusammenfügen bleiben die beiden Längen und die
Summe konkrete natürliche Zahlen. -/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary Gruppen2048.Binary.Space Gruppen2048.PcBalancedIndex

structure MatrixSummary (e k : ℕ) (f : List ℕ → ℕ) (t : IndexTree (List ℕ))
    (ms : List (List ℕ)) (n total : ℕ) : Prop where
  access : Reads t ms n
  keeps : ms.all (topStable e) = true
  valid : ms.all (matrixValid (e+k)) = true
  totals : valueTotal f ms total

variable {e k n m total extra : ℕ} {a b : List (List ℕ)}
  {l r : IndexTree (List ℕ)} {f : List ℕ → ℕ}

theorem MatrixSummary.one (hl : a.length = n) (hk : a.all (topStable e) = true)
    (hv : a.all (matrixValid (e+k)) = true) (ht : valueTotal f a total) :
    MatrixSummary e k f (.leaf a) a n total :=
  ⟨Reads.leaf hl, hk, hv, ht⟩

theorem MatrixSummary.join (w sum : ℕ)
    (ha : MatrixSummary e k f l a n total) (hb : MatrixSummary e k f r b m extra)
    (hw : w = n+m) (hs : sum = total+extra) :
    MatrixSummary e k f (.node n l r) (a ++ b) w sum := by
  refine ⟨Reads.join w ha.access hb.access hw, ?_, ?_, ?_⟩
  · rw [List.all_append,ha.keeps,hb.keeps]; rfl
  · rw [List.all_append,ha.valid,hb.valid]; rfl
  · rw [hs]
    exact ha.totals.append hb.totals

end Gruppen2048.PC.Plane
