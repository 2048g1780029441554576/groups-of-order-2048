module

public import Gruppen2048.PcMatchedBlock

/-! Die expliziten Wege belegen die Abdeckung. Die Fixpunktsumme trennt
die Vertreter, sobald die Zahl der Codes mit ihr übereinstimmt. -/

@[expose] public section

namespace Gruppen2048.PC.TwoTwoThree

open Mark

theorem piece_of_routes_count {p : List ℕ} {k n : ℕ} {rs : Code} {cs : List Code}
    {t : Code → ℕ → Bool} {gs : Moves} {rows : List (List ℕ)} {vs : List ℕ}
    {small : LineTable} {tree : BasisTree} {paths : List PlaneRoute}
    {bases : List (List ℕ)}
    (hm : Marked p rs gs) (hr : Ready p t rs) (hpos : 0 < p.length)
    (hv : viable rs t = vs) (hgood : GoodActions rs small)
    (hbase : BasisCover k vs bases) (hvalid : ∀ b ∈ bases, GoodBasis k vs b)
    (he : paths.map Prod.fst = bases) (hc : routesCheck tree small paths = true)
    (hz : tree.rows = rows) (hw : LayerRows t k rs rows cs)
    (hn : ∃ bs, BasisBlock p k rs bs ∧ bs.length = n)
    (hl : cs.length = n) : Piece p k rs cs := by
  refine piece_of_count hm hr hpos ?_ hw hn hl
  intro G _ _ hg hparent
  obtain ⟨b,hb,hb'⟩ := hbase.reach hv hvalid hm.bound hgood hc
    (fun _ h => he.symm ▸ h) hg hpos hr hparent
  rw [hz] at hb
  exact ⟨b,hb,hb'⟩

end Gruppen2048.PC.TwoTwoThree
