module

public import Gruppen2048.LayerBigBatch
public import Gruppen2048.LayerBigSetup

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Big

open Third Third.Pairing Third.Wide Third.Witness Third.Support Third.Moment Orb Root

set_option maxHeartbeats 1500000

variable {r n d e h k m t : ℕ} {ps : Places} {hp : GoodPlaces (r+n) m ps}
  {z : Setup r n e t} {hz : z.Ok m ps}

structure Piece (hp : GoodPlaces (r+n) m ps) (z : Setup r n e t)
    (hz : z.Ok m ps) (h k : ℕ) where
  rows : List Wire
  cols : Book
  get : Fits hp e z.x.src → Slice (z.fam hp hz) h k
  eq : ∀ hf, (get hf).rows = rows ∧ (get hf).cols = cols

noncomputable def Piece.join (a b : Piece hp z hz h k) : Piece hp z hz h k where
  rows := a.rows ++ b.rows
  cols := a.cols ++ b.cols
  get := fun hf => (a.get hf).join (b.get hf)
  eq := fun hf => ⟨congrArg₂ List.append (a.eq hf).1 (b.eq hf).1,
    congrArg₂ List.append (a.eq hf).2 (b.eq hf).2⟩

def goodNodes (z : Setup r n e t) (h k : ℕ) (xs : List (Node r n)) :=
  xs.all fun x => x.check t h k z.cs z.M z.masks z.l

theorem collect_info (s : Family (r+n) e) (ctx : Context s z.cs z.M z.masks z.tests (quad s))
    (sc : Scope r n s z.M) (h k : ℕ) (xs : List (Node r n)) (hx : goodNodes z h k xs = true) :
    (collect ctx sc z.l h k xs hx).rows = xs.map Node.w ∧
    (collect ctx sc z.l h k xs hx).cols = xs.flatMap Node.cols := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨hr,hv⟩ := ih (Bool.and_eq_true_iff.mp hx).2
    exact ⟨congrArg (List.cons x.w) hr,congrArg (List.append x.cols) hv⟩

noncomputable def pieceAt (hp : GoodPlaces (r+n) m ps) (z : Setup r n e t)
    (hz : z.Ok m ps) (h k : ℕ) (xs : List (Node r n)) (hx : goodNodes z h k xs = true) :
    Piece hp z hz h k where
  rows := xs.map Node.w
  cols := xs.flatMap Node.cols
  get := fun hf =>
    let w := z.prepare hp hz hf
    collect w.2.2.2 w.2.2.1 z.l h k xs hx
  eq := fun hf =>
    let w := z.prepare hp hz hf
    collect_info _ w.2.2.2 w.2.2.1 h k xs hx

structure Field (d e h k : ℕ) (ls : Book) where
  a : Fin ls.length → Frame d e h k
  valid : Listed a ls

def field {q : ℕ} {ls : Book} (a : Fin q → Frame d e h k) (hl : Listed a ls) :
    Field d e h k ls where
  a := fun i => a (Fin.cast hl.1 i)
  valid := ⟨rfl,fun i => hl.2 (Fin.cast hl.1 i)⟩

theorem field_block {q : ℕ} {ls : Book} {s : Family d e} (a : Fin q → Frame d e h k)
    (hl : Listed a ls) (hb : Block a s) : Block (field a hl).a s := by
  obtain rfl : ls.length = q := hl.1
  exact hb

def Piece.packed (x : Piece hp z hz h k) (hf : Fits hp e z.x.src) : Field (r+n) e h k x.cols :=
  field (x.get hf).a (by rw [← (x.eq hf).2]; exact (x.get hf).listed)

def Piece.page (x : Piece hp z hz h k)
    (hs : Scan h (grass z.x.src.2.1 h) z.M z.l x.rows = true) : Page hp e h k where
  keys := [z.x.src]
  size := x.cols.length
  cols := x.cols
  frames := fun w => (x.packed (w.fits _ (by simp))).a
  lines := fun w => (x.packed (w.fits _ (by simp))).valid
  done := by
    intro w
    have hf := w.fits z.x.src (by simp)
    obtain ⟨he,hd,sc,_⟩ := z.prepare hp hz hf
    apply Complete.one _ he
    apply field_block
    apply (x.get hf).toSegment.block (n := z.x.src.2.1) (l := z.l) sc.moves _ hd.le
    rw [(x.eq hf).1]
    exact hs

#print axioms pieceAt
#print axioms Piece.page

end Gruppen2048.Binary.Fourth.Layer.Big
