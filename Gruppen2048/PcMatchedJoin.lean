module

public import Gruppen2048.PcMatchedBlock

/-! Große Vertreterlisten werden in kleinen Blöcken geprüft. -/

@[expose] public section

namespace Gruppen2048.PC

open Mark

variable {p : List ℕ} {k : ℕ} {rs : Code} {cs ds : List Code}
    {t : Code → ℕ → Bool} {as bs : List (List ℕ)}

theorem LayerRows.append (h : LayerRows t k rs as cs) (u : LayerRows t k rs bs ds) :
    LayerRows t k rs (as ++ bs) (cs ++ ds) := by
  induction h with
  | nil => exact u
  | cons hr _ ih => exact .cons hr ih

theorem TwoTwoThree.piece_of_empty (h : FlagCoverAt p k rs []) :
    TwoTwoThree.Piece p k rs [] where
  cover := by
    intro G _ _ hg hc
    obtain ⟨_, hw, _⟩ := h hg hc
    contradiction
  ready := by simp
  sound := by simp
  block := ⟨.nil, by simp⟩

end Gruppen2048.PC
