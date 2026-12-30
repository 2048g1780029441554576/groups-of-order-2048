module

public import Gruppen2048.LayerPeakPiece

/-! Price a scanned page by its locally certified pieces, including empty ones. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Thin

open Third Third.Pairing Third.Wide Third.Witness Third.Support Third.Moment Orb Big Peak

variable {r n e h k m t : ℕ} {ps : Places} {hp : GoodPlaces (r+n) m ps}
  {z : Setup r n e t} {hz : z.Ok m ps} {p : Piece hp z hz h k} {x : ℕ}

theorem empty (p : Piece hp z hz h k) (he : p.cols.length = 0) : Due p 0 := by
  refine PieceSpan.due ?_ he
  intro hs
  simp

theorem scanned (ht : Due p x)
    (hs : Root.Scan h (grass z.x.src.2.1 h) z.M z.l p.rows = true) :
    Tall.Priced (p.page hs) x := by
  intro w
  unfold Piece.page Piece.packed
  simp only [field_sum]
  exact ht _

#print axioms empty
#print axioms scanned
end Gruppen2048.Binary.Fourth.Layer.Thin
