module

public import Gruppen2048.CubicFoldFlatBits

/-! Je ein geprüfter Vertreter der drei Lagen genügt für eine ganze
Dimension. Die Häufigkeiten werden im Beweis selbst berechnet. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold.Flat

variable {d e r : ℕ}

def testShape (d r : ℕ) (u : Desk.Item) (a b : Bool) : Bool :=
  boundedRank (d+1) u.1 == r+1 && low d u.1 == a && scalarIn d u.1 == b

theorem triple {a b c : Desk.Item} (he : e ≤ 6) (hr : r+1 ≤ 5) (hle : r+1 ≤ e)
    (ha : Desk.Valid (1 : First d) e a)
    (hb : Desk.Valid (1 : First d) e b)
    (hc : Desk.Valid (1 : First d) e c)
    (h : testShape d r a true false && testShape d r b false true &&
      testShape d r c false false) :
    byRank (highPart (1 : First d) e) (r+1) = combine d r a.2 b.2 c.2 := by
  simp only [testShape,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ar,af⟩,as'⟩,⟨⟨br,bf⟩,bs⟩⟩,⟨⟨cr,cf⟩,cs⟩⟩ := h
  refine rank_sum hr ?_ ?_ ?_
  · intro L hl
    have ns : ¬ splitOff L.val := fun hs => not_flat_of_splitOff L.val hs hl
    exact apply_rep he L.property hle ha ar (by simp [af,hl]) (by simp [as',ns])
  · intro L hs
    have nf := not_flat_of_splitOff L.val hs
    exact apply_rep he L.property hle hb br (by simp [bf,nf]) (by simp [bs,hs])
  · intro L nf ns
    exact apply_rep he L.property hle hc cr (by simp [cf,nf]) (by simp [cs,ns])

theorem triple_decode {a b c : Desk.Item} (hm : GoodMatrix d (axes d))
    (he : e ≤ 6) (hr : r+1 ≤ 5) (hle : r+1 ≤ e)
    (ha : Desk.Valid (decode d (axes d)) e a)
    (hb : Desk.Valid (decode d (axes d)) e b)
    (hc : Desk.Valid (decode d (axes d)) e c)
    (h : testShape d r a true false && testShape d r b false true &&
      testShape d r c false false) :
    byRank (highPart (1 : First d) e) (r+1) = combine d r a.2 b.2 c.2 := by
  rw [decode_axes hm] at ha hb hc
  exact triple he hr hle ha hb hc h

end Gruppen2048.Binary.Third.Pairing.Fold.Flat
