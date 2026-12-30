module

public import Gruppen2048.LayerRootRowSwitchProduct
public import Gruppen2048.LayerRootRowSwitchPlane

/-! Keep the five affine intersections in the same order as their cuts. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Project

open Switch

noncomputable def Work.direct (w : Work) :=
  2 ^ w.system.scale * Nat.card {y // accepts w.lower w.top w.system y}

inductive Ticket where
  | one (s : Work)
  | two (all left right equal origin : Work)

namespace Ticket

def cut : Ticket → Cut
  | .one s => .one s.system
  | .two a l r e o => .two a.system l.system r.system e.system o.system

def good : Ticket → Bool
  | .one s => s.ok
  | .two a l r e o => a.ok && l.ok && r.ok && e.ok && o.ok

noncomputable def amount : Ticket → ℕ
  | .one s => s.direct
  | .two a l r e o => a.direct + 2 * o.direct - (l.direct + r.direct + e.direct)

theorem correct {t : Ticket} (ht : t.good = true) : t.cut.points = t.amount := by
  cases t with
  | one w => exact Work.amount ht
  | two a l r e o =>
    simp only [good,Bool.and_eq_true] at ht
    obtain ⟨⟨⟨⟨ha,hl⟩,hr⟩,he⟩,ho⟩ := ht
    simp only [amount,Work.direct,cut,Cut.points,Cut.apply,
      Work.amount ha,Work.amount hl,Work.amount hr,Work.amount he,Work.amount ho]

end Ticket

def tickets (ms : List Mark) : List Cut :=
  ms.flatMap fun m => m.classes.flatMap fun c => c.trials.map Trial.cut

theorem approved {ts us : List Ticket} (ht : ts.all Ticket.good = true)
    (hu : us.all Ticket.good = true) : (ts ++ us).all Ticket.good = true := by
  rw [List.all_append,ht,hu]; rfl

structure Confirmed (ms : List Mark) (ts : List Ticket) : Prop where
  checks : ts.all Ticket.good = true
  inputs : tickets ms = ts.map Ticket.cut

namespace Confirmed

variable {ms ns : List Mark} {ts us : List Ticket}

theorem append (ht : Confirmed ms ts) (hu : Confirmed ns us) : Confirmed (ms++ns) (ts++us) := by
  refine ⟨approved ht.checks hu.checks,?_⟩
  rw [List.map_append,← ht.inputs,← hu.inputs]
  exact List.flatMap_append

theorem amounts (ht : Confirmed ms ts) :
    (tickets ms).map Cut.points = ts.map Ticket.amount := by
  rw [ht.inputs,List.map_map]
  exact List.map_congr_left (fun t h => Ticket.correct (List.all_eq_true.mp ht.checks t h))

theorem trial (ht : Confirmed ms ts) (i : Fin (tickets ms).length) :
    ∃ j : Fin ts.length, i.val = j.val ∧ (tickets ms).get i = (ts.get j).cut ∧
      ((tickets ms).get i).points = (ts.get j).amount := by
  have he : (tickets ms).length = ts.length := by rw [ht.inputs,List.length_map]
  let j := i.cast he
  have hi : (tickets ms).get i = (ts.get j).cut := by
    have hu := congrArg (fun l : List Cut => l[i.val]?) ht.inputs
    rw [List.getElem?_eq_getElem i.isLt,List.getElem?_map,
      List.getElem?_eq_getElem (i.isLt.trans_eq he),Option.map_some,Option.some.injEq] at hu
    exact hu
  exact ⟨j,rfl,hi,hi ▸ Ticket.correct (List.all_eq_true.mp ht.checks _ (ts.get_mem j))⟩

end Confirmed

#print axioms Ticket.correct
#print axioms Confirmed.append
#print axioms Confirmed.amounts
#print axioms Confirmed.trial

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Project
