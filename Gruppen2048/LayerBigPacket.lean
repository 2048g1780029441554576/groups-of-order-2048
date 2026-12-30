module

public import Gruppen2048.LayerBigRun
public import Gruppen2048.LayerRootTally

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Big

open Third Third.Pairing Third.Wide Third.Witness Third.Support Third.Moment Orb Root

set_option maxHeartbeats 1500000

variable {r n e h k m t : ℕ} {ps : Places} {hp : GoodPlaces (r+n) m ps}
  {z : Setup r n e t} {hz : z.Ok m ps} {s : Family (r+n) e}
  {f : ℕ → ℕ} {i j b u v : ℕ} {x y : Piece hp z hz h k}

theorem tally_nodes (ctx : Context s z.cs z.M z.masks z.tests (quad s))
    (sc : Scope r n s z.M) (h k : ℕ) (xs : List (Node r n)) (hx : goodNodes z h k xs = true)
    (f : ℕ → ℕ) (i : ℕ) (ha : addresses h z.M z.l f i (xs.map Node.item) = true) :
    Packet s z.l f i (i+xs.length) (weigh h z.M z.l (xs.map Node.item))
      (collect ctx sc z.l h k xs hx).a := by
  induction xs generalizing i with
  | nil => exact Packet.zero s z.l f i
  | cons x xs ih =>
    have hv := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp hx).1).1).1
    have hw := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp hv).1).1).1
    have hl := Bool.and_eq_true_iff.mp ha
    have hh : Packet s z.l f i (i+1) (tags h z.M z.l x.w).length
        (Root.piece ctx (h := h) (k := k) (l := z.l) x.item hv).a :=
      Packet.one ctx.moves (A := x.w.dat ctx.cross hw) rfl (x.w.dat_fits ctx.cross hw)
        (Root.piece ctx (h := h) (k := k) (l := z.l) x.item hv).checked (Nat.beq_eq.mp hl.1)
    rw [List.length_cons,show i + (xs.length + 1) = i + 1 + xs.length by omega]
    exact hh.join (ih (Bool.and_eq_true_iff.mp hx).2 (i+1) hl.2)

def Rated (x : Piece hp z hz h k) (f : ℕ → ℕ) (i j u : ℕ) :=
  ∀ hf, Packet (z.fam hp hz) z.l f i j u (x.get hf).a

theorem rated (hp : GoodPlaces (r+n) m ps) (z : Setup r n e t) (hz : z.Ok m ps)
    (h k : ℕ) (xs : List (Node r n)) (hx : goodNodes z h k xs = true)
    (f : ℕ → ℕ) (i : ℕ) (ha : addresses h z.M z.l f i (xs.map Node.item) = true)
    (hw : weigh h z.M z.l (xs.map Node.item) = u) :
    Rated (pieceAt hp z hz h k xs hx) f i (i+xs.length) u := by
  subst u
  intro hf
  have H := z.prepare hp hz hf
  exact tally_nodes H.2.2.2 H.2.2.1 h k xs hx f i ha

theorem Rated.join (hx : Rated x f i j u) (hy : Rated y f j b v) :
    Rated (x.join y) f i b (u+v) := fun hf => (hx hf).join (hy hf)

def Piece.closed (x : Piece hp z hz h k) (hs : Rated x f 0 j u)
    (hu : grass z.x.src.2.1 h ≤ u) : Page hp e h k where
  keys := [z.x.src]
  size := x.cols.length
  cols := x.cols
  frames := fun w => (x.packed (w.fits _ (by simp))).a
  lines := fun w => (x.packed (w.fits _ (by simp))).valid
  done := by
    intro w
    have hf := w.fits z.x.src (by simp)
    obtain ⟨he,hd,_,_⟩ := z.prepare hp hz hf
    apply Complete.one _ he
    apply field_block
    exact (hs hf).block hd.le hu

#print axioms rated
#print axioms Piece.closed


end Gruppen2048.Binary.Fourth.Layer.Big
