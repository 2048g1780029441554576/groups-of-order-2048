module

public import Gruppen2048.LayerTallSpan
public import Gruppen2048.LayerBigPacket

/-! Große Seiten werden erst nach dem Nachweis der Einzelpreise zusammengesetzt.
Die Umnummerierung der Rahmen beim Packen ändert die Summe nicht. -/
@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Peak

open Third Third.Pairing Third.Wide Third.Witness Third.Support Third.Moment Orb Big

variable {r n d e h k m t : ℕ} {ps : Places} {hp : GoodPlaces (r+n) m ps}
  {z : Setup r n e t} {hz : z.Ok m ps} {p q : Piece hp z hz h k}
  {i j a b x y : ℕ}

noncomputable def pieceFee (p : Piece hp z hz h k) (hs : Big.Fits hp e z.x.src) (i : ℕ) :=
  if hi : i < p.cols.length then Tall.fee ((p.packed hs).a ⟨i,hi⟩) else 0

def PieceSpan (p : Piece hp z hz h k) (i a x : ℕ) :=
  ∀ hs, ∑ j : Fin a, pieceFee p hs (i+j.val) = x

theorem PieceSpan.one (hi : i < p.cols.length) (u : Frame (r+n) e h k)
    (hu : ∀ hs, (p.packed hs).a ⟨i,hi⟩ = u)
    {xs : List Tall.Item} (hx : Tall.Rated u xs) (hl : p.cols[i]! = Tall.lines xs)
    (hn : Tall.numerator xs / Tall.denom xs = x) : PieceSpan p i 1 x := by
  intro hs
  rw [Fin.sum_univ_one, Fin.val_zero, Nat.add_zero, pieceFee, dif_pos hi]
  apply Tall.cost ((p.packed hs).valid.2 ⟨i,hi⟩) _ hl hn
  rw [hu hs]
  exact hx

theorem PieceSpan.join (hx : PieceSpan p i a x) (hy : PieceSpan p (i+a) b y) :
    PieceSpan p i (a+b) (x+y) := by
  intro hs
  rw [Fin.sum_univ_add]
  simp only [Fin.coe_castAdd,Fin.val_natAdd,← Nat.add_assoc,hx hs,hy hs]

def Due (p : Piece hp z hz h k) (x : ℕ) :=
  ∀ hs, ∑ i, Tall.fee ((p.get hs).a i) = x

theorem field_sum {ls : Book} (v : Fin a → Frame d e h k) (hl : Listed v ls) :
    ∑ i, Tall.fee ((field v hl).a i) = ∑ i, Tall.fee (v i) := by
  obtain rfl : ls.length = a := hl.1
  rfl

theorem PieceSpan.due (hs : PieceSpan p 0 a x) (he : p.cols.length = a) : Due p x := by
  subst a
  intro h
  have hh := hs h
  simp only [Nat.zero_add, pieceFee, Fin.isLt, ↓reduceDIte, Fin.eta] at hh
  unfold Piece.packed at hh
  rwa [field_sum] at hh

theorem Due.join (hx : Due p x) (hy : Due q y) : Due (p.join q) (x+y) := by
  intro hs
  change (∑ i : Fin ((p.get hs).size + (q.get hs).size),
    Tall.fee (Fin.append (p.get hs).a (q.get hs).a i)) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, hx hs, hy hs]

theorem Due.priced {f : ℕ → ℕ} {u : ℕ} (ht : Due p x)
    (hs : Big.Rated p f 0 j u) (hu : grass z.x.src.2.1 h ≤ u) :
    Tall.Priced (p.closed hs hu) x := by
  intro w
  unfold Piece.closed Piece.packed
  simp only [field_sum]
  exact ht _

#print axioms PieceSpan.one
#print axioms PieceSpan.join
#print axioms PieceSpan.due
#print axioms Due.join
#print axioms Due.priced

end Gruppen2048.Binary.Fourth.Layer.Peak
