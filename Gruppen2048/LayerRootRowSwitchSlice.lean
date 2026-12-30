module

public import Gruppen2048.LayerRootRowSwitchTickets

/-! Extract the affine checks for any conjugacy class, including empty slices. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold

namespace Project

private theorem middle {α β : Type} (f : α → List β) (xs : List α) (i : Fin xs.length) :
    xs.flatMap f =
      (xs.take i.val).flatMap f ++ (f (xs.get i) ++ (xs.drop (i.val+1)).flatMap f) := by
  have he := congrArg (List.flatMap f) (List.take_append_drop i.val xs).symm
  rw [List.drop_eq_getElem_cons i.isLt,List.flatMap_append,List.flatMap_cons] at he
  exact he

def classCuts (c : Class) := c.trials.map Trial.cut

def entries (m : Mark) := m.classes.flatMap classCuts

def offset (ms : List Mark) (i : Fin ms.length) (j : Fin (ms.get i).classes.length) :=
  (tickets (ms.take i.val)).length +
    (((ms.get i).classes.take j.val).flatMap classCuts).length

def chunk {ms : List Mark} (ts : List Ticket) (i : Fin ms.length)
    (j : Fin (ms.get i).classes.length) :=
  (ts.drop (offset ms i j)).take (((ms.get i).classes.get j).trials.length)

theorem atClass (ms : List Mark) (i : Fin ms.length) (j : Fin (ms.get i).classes.length) :
    ((tickets ms).drop (offset ms i j)).take (((ms.get i).classes.get j).trials.length) =
      classCuts ((ms.get i).classes.get j) := by
  change (((ms.flatMap entries).drop _).take _) = _
  unfold offset
  rw [← List.drop_drop,middle entries ms i]
  have hlen : (tickets (ms.take i.val)).length = ((ms.take i.val).flatMap entries).length := rfl
  rw [hlen,List.drop_left]
  unfold entries
  rw [middle classCuts _ j,List.append_assoc,List.drop_left,List.append_assoc]
  apply List.take_left'
  simp only [classCuts,List.length_map]

namespace Confirmed

variable {ms : List Mark} {ts : List Ticket}

theorem cuts (ht : Confirmed ms ts) (i : Fin ms.length) (j : Fin (ms.get i).classes.length) :
    (chunk ts i j).map Ticket.cut = classCuts ((ms.get i).classes.get j) := by
  rw [chunk,List.map_take,List.map_drop,← ht.inputs,atClass]

theorem classAmounts (ht : Confirmed ms ts) (i : Fin ms.length)
    (j : Fin (ms.get i).classes.length) :
    ((((ms.get i).classes.get j).trials).map (fun t => t.cut.points)).sum =
      ((chunk ts i j).map Ticket.amount).sum := by
  rw [chunk,List.map_take,List.map_drop,← ht.amounts,← List.map_drop,← List.map_take,
    atClass,classCuts,List.map_map]
  rfl

end Confirmed

#print axioms atClass
#print axioms Confirmed.cuts
#print axioms Confirmed.classAmounts

end Project

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold
