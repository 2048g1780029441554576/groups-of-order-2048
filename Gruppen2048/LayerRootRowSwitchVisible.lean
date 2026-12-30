module

public import Gruppen2048.LayerRootRowSwitchTail

/-! The two-row test counts independent projections of actual affine solutions. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold

namespace Project

open Third Third.Pairing Third.Wide Switch Eval

variable {a l r e o : Work} {u : Slices}

def front (a : Work) (y : a.Domain) : Vec (depth a) :=
  fun i => lastBits 39 (depth a + depth a) y.2.val (Fin.castAdd (depth a) i)

def back (a : Work) (y : a.Domain) : Vec (depth a) :=
  fun i => lastBits 39 (depth a + depth a) y.2.val (Fin.natAdd (depth a) i)

def visible : Ticket → Bool
  | .one a => match a.system.extra with
    | none => a.lower.cols.length == 61
    | some p => single a p
  | .two a .. =>
    (39 + (depth a + depth a) == a.lower.cols.length) && (a.lower.start >>> 39 == 0)

def permitted (a : Work) (y : a.Domain) : Prop :=
  match a.system.extra with
  | none => True
  | some _ => lastBits 50 (a.lower.cols.length-50) y.2.val ≠ 0

def Active : Ticket → Type
  | .one a => {y : a.Domain // permitted a y}
  | .two a .. => {y : a.Domain // independent (front a y) (back a y)}

theorem rows (ha : a.ok = true) (hv : visible (.two a l r e o) = true) (y : a.Domain) :
    front a y = matrix (depth a) a.system.cols.length ((extraRows a).map (low (depth a)))
        ((Work.freeEquiv ha).symm y).2.val ∧
    back a y = matrix (depth a) a.system.cols.length ((extraRows a).map (high (depth a)))
        ((Work.freeEquiv ha).symm y).2.val := by
  simp only [visible,Bool.and_eq_true,beq_iff_eq] at hv
  obtain ⟨x,rfl⟩ := (Work.freeEquiv ha).surjective y
  rw [Equiv.symm_apply_apply]
  constructor
  · funext i
    rw [front,last_free ha hv.1 hv.2,left_entry]
    rfl
  · funext i
    rw [back,last_free ha hv.1 hv.2,right_entry]
    rfl

theorem plane_card (ht : (Ticket.two a l r e o).good = true)
    (hv : visible (.two a l r e o) = true) (h : cuts a l r e o u = true) :
    Nat.card (Active (.two a l r e o)) = (Ticket.two a l r e o).amount := by
  have ha : a.ok = true := by
    simp only [Ticket.good,Bool.and_eq_true] at ht
    exact ht.1.1.1.1
  refine Eq.trans ?_ (select ht h).card
  change Nat.card {y : a.Domain // independent (front a y) (back a y)} =
    Nat.card {y : a.Domain // independent
      (matrix (depth a) a.system.cols.length ((extraRows a).map (low (depth a)))
        ((Work.freeEquiv ha).symm y).2.val)
      (matrix (depth a) a.system.cols.length ((extraRows a).map (high (depth a)))
        ((Work.freeEquiv ha).symm y).2.val)}
  exact Nat.card_congr (Equiv.subtypeEquivRight fun y => by
    rw [(rows ha hv y).1,(rows ha hv y).2])

theorem active_card {t : Ticket} (ht : t.good = true) (hv : visible t = true)
    (h : verified t u = true) : Nat.card (Active t) = t.amount := by
  cases t with
  | one a =>
    have hh (y : a.Domain) : permitted a y := by
      unfold permitted
      cases hp : a.system.extra with
      | none => trivial
      | some p => exact nonzero ht hp (by simpa only [visible,hp] using hv) y
    exact (Nat.card_congr (Equiv.subtypeUnivEquiv hh)).trans a.card
  | two a l r e o => exact plane_card (u := u) ht hv h

#print axioms rows
#print axioms plane_card
#print axioms active_card

end Project

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold
