module

public import Gruppen2048.PcPieceRun
public import Gruppen2048.ShortNextLayer

@[expose] public section
namespace Gruppen2048.PC.TwoTwoThree

set_option maxRecDepth 65536
variable {p : List ℕ} {k : ℕ} {r : Code} {xs ys zs : List Code}

theorem PieceRun.singleNext (h : Piece p k r xs) : PieceRun p k [r] xs := by
  simpa only [List.append_nil] using PieceRun.cons h PieceRun.nil

theorem PieceRun.endNext (h : PieceRun p k xs ys) (t : PieceRun p k zs []) :
    PieceRun p k (xs ++ zs) ys := by
  simpa only [List.append_nil] using h.append t

#print axioms PieceRun.singleNext
#print axioms PieceRun.endNext
end Gruppen2048.PC.TwoTwoThree
