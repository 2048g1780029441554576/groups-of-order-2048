module

public import Gruppen2048.LayerOrbLedger

/-! Der spätere Nachweis zu den Vertretern kann an den lokalen
Gruppierungen geführt werden. Die Zerlegung ist eine Äquivalenz. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Orb.Ledger

open Third Third.Support

variable {d e h k m n s t : ℕ} {a : Fin n → Frame d e h k} {a' : Fin m → Frame d e h k}

def LocalRows (r : Frame d e h k) (ls : List Line) (u : Eval.Block) :=
  ∀ j : Fin u.entries.length, ∃ P : stab r, Encodes P.val (atLine ls j.val).1 ∧
    ∃ o : Start r.2, o.Explains P (u.entries.get j).code

def Complete (x : Ledger a s) :=
  ∀ i, LocalRows (a i) x.book[i.val]! (x.block i)

theorem complete_iff (x : Ledger a s) :
    x.Complete ↔ ∀ i j, ∃ o : Start (a i).2,
      o.Explains ((x.groups i).rep j) ((x.block i).entries.get j).code := by
  constructor
  · intro hx i j
    obtain ⟨P,hP,ho⟩ := hx i j
    have he : P = (x.groups i).rep j := Subtype.ext (encodes_eq hP ((x.ready i).encodes j))
    rwa [← he]
  · intro hx i j
    exact ⟨_,(x.ready i).encodes j,hx i j⟩

theorem block_left (x : Ledger a s) (y : Ledger a' t) (i : Fin n) :
    (x.join y).block (Fin.castAdd m i) = x.block i := by
  change (x.blocks ++ y.blocks)[i.val]'(by simp [← x.len,← y.len]; omega) =
    x.blocks[i.val]'(i.isLt.trans_eq x.len)
  rw [List.getElem_append_left (i.isLt.trans_eq x.len)]

theorem block_right (x : Ledger a s) (y : Ledger a' t) (i : Fin m) :
    (x.join y).block (Fin.natAdd n i) = y.block i := by
  change (x.blocks ++ y.blocks)[n+i.val]'(by simp [← x.len,← y.len]) =
    y.blocks[i.val]'(i.isLt.trans_eq y.len)
  rw [List.getElem_append_right (by rw [← x.len]; omega)]
  simp [← x.len]

theorem lines_left (x : Ledger a s) (y : Ledger a' t) (i : Fin n) :
    (x.join y).book[(Fin.castAdd m i).val]! = x.book[i.val]! := by
  change (x.book ++ y.book)[i.val]! = _
  have hx := i.isLt.trans_eq x.listed.1.symm
  rw [getElem!_pos _ i.val (by simp [x.listed.1,y.listed.1]; omega),
    List.getElem_append_left hx,getElem!_pos x.book i.val hx]

theorem lines_right (x : Ledger a s) (y : Ledger a' t) (i : Fin m) :
    (x.join y).book[(Fin.natAdd n i).val]! = y.book[i.val]! := by
  change (x.book ++ y.book)[n+i.val]! = _
  rw [getElem!_pos _ _ (by simp [x.listed.1,y.listed.1]),
    List.getElem_append_right (by rw [x.listed.1]; omega),
    getElem!_pos y.book i.val (i.isLt.trans_eq y.listed.1.symm)]
  simp [x.listed.1]

theorem complete_join (x : Ledger a s) (y : Ledger a' t) :
    (x.join y).Complete ↔ x.Complete ∧ y.Complete := by
  constructor
  · intro h
    constructor
    · intro i
      have hh := h (Fin.castAdd m i)
      rwa [Fin.append_left,lines_left,block_left] at hh
    · intro i
      have hh := h (Fin.natAdd n i)
      rwa [Fin.append_right,lines_right,block_right] at hh
  · rintro ⟨h,g⟩ i
    induction i using Fin.addCases with
    | left j =>
      rw [Fin.append_left,lines_left,block_left]
      exact h j
    | right j =>
      rw [Fin.append_right,lines_right,block_right]
      exact g j

theorem Complete.join {x : Ledger a s} {y : Ledger a' t}
    (hx : x.Complete) (hy : y.Complete) : (x.join y).Complete :=
  (complete_join x y).mpr ⟨hx,hy⟩

theorem complete_empty (a : Fin 0 → Frame d e h k) : (Ledger.empty a).Complete :=
  fun i => Fin.elim0 i

#print axioms complete_iff
#print axioms complete_join
#print axioms complete_empty

end Gruppen2048.Binary.Fourth.Layer.Orb.Ledger
