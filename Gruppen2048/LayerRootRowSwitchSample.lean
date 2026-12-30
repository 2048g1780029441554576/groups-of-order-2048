module

public import Gruppen2048.LayerRootRowSwitchTickets

/-! The two-row inclusion-exclusion has a concrete domain of independent rows. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold

namespace Project

open Third Third.Pairing Switch
open scoped Classical

abbrev Work.Domain (a : Work) :=
  Vec a.system.scale × {y // accepts a.lower a.top a.system y}

theorem Work.card (a : Work) : Nat.card a.Domain = a.direct := by
  have hc : Nat.card (Vec a.system.scale) = 2^a.system.scale := by
    rw [Nat.card_eq_fintype_card,vec_card]
  rw [Domain,Nat.card_prod,hc,direct]

inductive Sample : Ticket → Type where
  | one (a : Work) : Sample (.one a)
  | two {a l r e o : Work} {n : ℕ} (x y : a.Domain → Vec n)
    (left : l.Domain ≃ {s // x s = 0}) (right : r.Domain ≃ {s // y s = 0})
    (equal : e.Domain ≃ {s // x s = y s}) (origin : o.Domain ≃ {s // x s = 0 ∧ y s = 0}) :
    Sample (.two a l r e o)

namespace Sample

variable {t : Ticket}

def domain : {t : Ticket} → Sample t → Type
  | _, .one a => a.Domain
  | _, .two x y .. => {s // independent (x s) (y s)}

theorem card (s : Sample t) : Nat.card s.domain = t.amount := by
  cases s with
  | one a => exact a.card
  | @two a l r e o n x y hl hr he ho =>
    let := Fintype.ofFinite a.Domain
    have hh := plane_count x y
    rw [← Nat.card_congr hl,← Nat.card_congr hr,← Nat.card_congr he,← Nat.card_congr ho,
      a.card,l.card,r.card,e.card,o.card] at hh
    change Nat.card {s // independent (x s) (y s)} =
      a.direct + 2 * o.direct - (l.direct + r.direct + e.direct)
    omega

end Sample

#print axioms Work.card
#print axioms Sample.card

end Project

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold
