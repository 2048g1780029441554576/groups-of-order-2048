module

public import Gruppen2048.CubicFoldCubeCalc
public import Gruppen2048.CubicFoldDeskBlock

/-! For a large table, a strict ordering of the masks certifies all pairwise inequalities. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold.Peel

theorem ordered {d m k n : ℕ} {ps : Places} {gs vs : Rows} {a : Record} {rows : List Record}
    (h : gainBelow d m k ps (tests d) gs a.basis vs = n)
    (hc : (let prev := rows.filter (Record.smaller d a)
      Record.valid d gs vs a &&
        prev.length == properCount a.basis.length a.cols &&
        Desk.sorted (2^(2^(d+1))) 0 (prev.map (fun b => spanMask d b.basis)).reverse &&
        (prev.map Record.amount).sum + a.amount == n) = true)
    (ht : Record.table d m k ps (tests d) gs vs rows = true) :
    Record.table d m k ps (tests d) gs vs (a :: rows) = true := by
  refine step h ?_ ht
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hc ⊢
  exact ⟨⟨hc.1.1,List.nodup_reverse.mp (Desk.sorted_ok hc.1.2).2.1⟩,hc.2⟩

end Gruppen2048.Binary.Third.Pairing.Fold.Peel
