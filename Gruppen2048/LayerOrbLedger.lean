module

public import Gruppen2048.LayerOrbSmall
public import Gruppen2048.LayerPacket

/-! Rückkehr von den komprimierten Zahlenpaketen zur ursprünglichen
Reihenfolge der Rahmen. Verwendet werden nur geprüfte Blöcke.
Die Summen werden für die tatsächlich eingesetzten Blöcke neu bewiesen. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Orb

open Third

variable {d e h k m n s t : ℕ}

abbrev Verified := {u : Eval.Block // u.check = true}

def fromRows (us : List Eval.Block) (hu : Eval.checked us = true) (i : Fin us.length) : Verified :=
  ⟨us.get i,List.all_eq_true.mp hu _ (us.get_mem i)⟩

def fromPackets (ps : List Eval.Packet) (hp : Eval.checked (Eval.expand ps) = true)
    (i : Fin ps.length) (hi : 0 < (ps.get i).1) : Verified := by
  refine ⟨(ps.get i).2,List.all_eq_true.mp hp _ ?_⟩
  apply List.mem_flatMap.mpr
  exact ⟨_,ps.get_mem i,List.mem_replicate.mpr ⟨Nat.ne_of_gt hi,rfl⟩⟩

def due (u : Verified) :=
  (u.val.entries.map fun e => e.weight * e.expected).sum / u.val.order

theorem due_ok (u : Verified) : u.val.term = due u := by
  have hc := u.property
  simp only [Eval.Block.check,Bool.and_eq_true,List.all_eq_true] at hc
  unfold Eval.Block.term Eval.Block.num due
  congr 2
  apply List.map_congr_left
  intro x hx
  have he := (Bool.and_eq_true_iff.mp (hc.1.1.1 x hx)).2
  rw [beq_iff_eq.mp he]

def items (xs : List Verified) := xs.map Subtype.val

theorem issued (xs : List Verified) :
    Eval.checked (items xs) = true ∧ Eval.total (items xs) = (xs.map due).sum := by
  constructor
  · apply List.all_eq_true.mpr
    intro b hb
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hb
    exact x.property
  · rw [Eval.total,items,List.map_map]
    exact congrArg List.sum (List.map_congr_left fun x _ => due_ok x)

structure Ledger (a : Fin n → Frame d e h k) (s : ℕ) where
  book : Book
  blocks : List Eval.Block
  listed : Listed a book
  weights : book.map (List.map Prod.snd) = blocks.map (fun b => b.entries.map Eval.Entry.weight)
  numbers : Eval.checked blocks = true ∧ Eval.total blocks = s

namespace Ledger
variable {a : Fin n → Frame d e h k} {a' : Fin m → Frame d e h k}

def issue {ls : Book} (hl : Listed a ls) (xs : List Verified)
    (hw : ls.map (List.map Prod.snd) = (items xs).map (fun b => b.entries.map Eval.Entry.weight))
    (hs : (xs.map due).sum = s) : Ledger a s :=
  ⟨ls,items xs,hl,hw,(issued xs).1,(issued xs).2.trans hs⟩

def empty (a : Fin 0 → Frame d e h k) : Ledger a 0 :=
  ⟨[],[],⟨rfl,fun i => Fin.elim0 i⟩,rfl,rfl,rfl⟩

def join (x : Ledger a s) (y : Ledger a' t) : Ledger (Fin.append a a') (s+t) :=
  ⟨x.book ++ y.book,x.blocks ++ y.blocks,x.listed.append y.listed,
    by rw [List.map_append,x.weights,y.weights,List.map_append],
    Eval.join_checked x.numbers y.numbers⟩

theorem len (x : Ledger a s) : n = x.blocks.length := by
  simpa only [List.length_map,x.listed.1] using congrArg List.length x.weights

def block (x : Ledger a s) (i : Fin n) := x.blocks.get (i.cast x.len)

theorem ready (x : Ledger a s) (i : Fin n) :
    Ready (a i) (x.block i) x.book[i.val]! := by
  refine ⟨x.listed.2 i,?_⟩
  have hi := i.isLt.trans_eq x.listed.1.symm
  have hj := i.isLt.trans_eq x.len
  have he := congrArg (fun ws : List (List ℕ) => ws[i.val]?) x.weights
  simp only [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
    Option.map_some,Option.some.injEq] at he
  rw [getElem!_pos x.book i.val hi]
  exact he

noncomputable def groups (x : Ledger a s) (i : Fin n) : Grouping (a i) (x.block i) :=
  (x.ready i).group

theorem remaining (x : Ledger a s) (hs : d+e+h+k = 11) (hd : 0 < d) (he : 0 < e)
    (hh : 0 < h) (hk : 0 < k) (hj : Separate a)
    (ha : ∀ p : Fourth.Label d e h k, ∃ i P, Link (base p) (a i) P)
    (codes : ∀ i j, ∃ o : Start (a i).2, o.Explains ((x.groups i).rep j)
      ((x.block i).entries.get j).code) : profileCount [d,e,h,k] = s := by
  rw [profile_realized hs hd he hh hk a hj ha,← x.numbers.2,Eval.total,list_sum_fin]
  let f := finCongr x.len
  rw [← Equiv.sum_comp f]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hu : (x.block i).check = true :=
    List.all_eq_true.mp x.numbers.1 _ (List.get_mem x.blocks (i.cast x.len))
  apply grouped _ _ (x.groups i) hu
  intro j
  simp only [Eval.Block.check,Bool.and_eq_true,List.all_eq_true] at hu
  have hc := hu.1.1.1 _ (List.get_mem (x.block i).entries j)
  obtain ⟨o,ho⟩ := codes i j
  exact o.explained_fixed _ (Bool.and_eq_true_iff.mp hc).1 ho

#print axioms issue
#print axioms join
#print axioms remaining
end Ledger
end Gruppen2048.Binary.Fourth.Layer.Orb
