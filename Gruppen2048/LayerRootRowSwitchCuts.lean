module

public import Gruppen2048.LayerRootRowSwitchKernel
public import Gruppen2048.LayerRootRowSwitchHalves

/-! Each of the four restricted systems cuts out the stated part of the full domain. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold

namespace Project

open Third Third.Pairing Third.Wide Switch Eval

variable {m : ℕ} {a b l r e o : Work} {rs cs : List ℕ}

noncomputable def pieceEquiv (ha : a.ok = true) (hb : b.ok = true)
    (ht : restriction a b m rs cs = true) (p : a.Domain → Prop)
    (h : ∀ y, condition a m rs y ↔ p (Work.freeEquiv ha y)) :
    b.Domain ≃ {y // p y} :=
  (Work.freeEquiv hb).symm.trans ((restrictFree ha hb ht).trans
    ((Work.freeEquiv ha).subtypeEquiv h))

structure Slices where
  left : List ℕ
  right : List ℕ
  equal : List ℕ
  origin : List ℕ

def extraRows (a : Work) := a.lower.free.map (· >>> 39)
def depth (a : Work) := (a.lower.cols.length - 39) / 2

def cuts (a l r e o : Work) (u : Slices) :=
  let m := depth a
  let zs := extraRows a
  restriction a l m (zs.map (low m)) u.left &&
    restriction a r m (zs.map (high m)) u.right &&
    restriction a e m (zs.map (diff m)) u.equal &&
    restriction a o (m+m) zs u.origin

noncomputable def select {u : Slices} (ht : (Ticket.two a l r e o).good = true)
    (h : cuts a l r e o u = true) : Sample (.two a l r e o) := by
  simp only [Ticket.good,Bool.and_eq_true] at ht
  simp only [cuts,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha,hl⟩,hr⟩,he⟩,ho⟩ := ht
  obtain ⟨⟨⟨wl,wr⟩,we⟩,wo⟩ := h
  let m := depth a
  let zs := extraRows a
  let x (y : a.Domain) := matrix m a.system.cols.length (zs.map (low m))
    ((Work.freeEquiv ha).symm y).2.val
  let y (z : a.Domain) := matrix m a.system.cols.length (zs.map (high m))
    ((Work.freeEquiv ha).symm z).2.val
  refine Sample.two x y (pieceEquiv ha hl wl _ ?_) (pieceEquiv ha hr wr _ ?_)
    (pieceEquiv ha he we _ ?_) (pieceEquiv ha ho wo _ ?_)
  · intro z
    simp only [x,Equiv.symm_apply_apply]
    rfl
  · intro z
    simp only [y,Equiv.symm_apply_apply]
    rfl
  · intro z
    simp only [x,y,Equiv.symm_apply_apply]
    exact diff_eq zs z.2.val
  · intro z
    simp only [x,y,Equiv.symm_apply_apply]
    exact both_eq zs z.2.val

def verified : Ticket → Slices → Bool
  | .one _, _ => true
  | .two a l r e o, u => cuts a l r e o u

noncomputable def sampleOf {t : Ticket} {u : Slices} (ht : t.good = true)
    (h : verified t u = true) : Sample t := by
  cases t with
  | one a => exact .one a
  | two a l r e o => exact select (u := u) ht h

#print axioms select
#print axioms sampleOf

end Project

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold
