module

public import Gruppen2048.LayerOrbIndex
public import Gruppen2048.LayerRootSolo

/-! Die Reihenfolge stammt direkt aus Root.pieceWith und Root.batch.
    Jeder obere Eintrag erhält genau ein Ticket. -/
@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Orb

open Third Third.Pairing Third.Wide Third.Support Root

variable {d e h k n b : ℕ} {s : Family d e} {cs : List (List ℕ)} {M : List PQ}
  {l : Rays} {m : Masks e d} {ts : Fin n → Sample} {q : Vec d → Vec e}

def pairsOk {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a::as, b::bs => f a b && pairsOk f as bs
  | _, _ => false

theorem pairs_ok {α β : Type} {f : α → β → Bool} {as : List α} {bs : List β}
    (h : pairsOk f as bs = true) :
    bs.length = as.length ∧ ∀ (i : Fin as.length) (j : Fin bs.length),
      i.val = j.val → f (as.get i) (bs.get j) = true := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => exact ⟨rfl,fun i => Fin.elim0 i⟩
    | cons => contradiction
  | cons a as ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨hl,hh⟩ := ih h1
      refine ⟨congrArg Nat.succ hl,?_⟩
      rintro ⟨_|i,hi⟩ ⟨_|j,hj⟩ he
      · exact h0
      · contradiction
      · contradiction
      · exact hh ⟨i,Nat.lt_of_succ_lt_succ hi⟩ ⟨j,Nat.lt_of_succ_lt_succ hj⟩ (Nat.succ.inj he)

def movesAt (d h k : ℕ) (x : Item) :=
  if k < x.dim then x.active else [(units d,units h)]

def checkPage (e h k b : ℕ) (cs : List (List ℕ)) (M : List PQ) (l : Rays)
    (x : Item) (zs : List (Ticket d)) :=
  pairsOk (fun c z => z.check e h k b (tags h M l x.w).length cs x.w c.w
    (movesAt d h k x) x.probes) x.caps zs

def leaf (zs : List (Ticket d)) : Book := zs.map fun z => z.lib.lines

theorem listPiece (cr : Table2 (crossMap s) cs) (hm : m.Valid ts q) (hq : ∀ y, quad s y = q y)
    (x : Item) (act : k < x.dim → Action s M)
    (hx : x.check n h k cs M m l = true)
    (hv : ∀ y ∈ M, Change s y) (hb : Nat.card (Third.Wide.parent s) ≤ b)
    (zs : List (Ticket d)) (ht : checkPage e h k b cs M l x zs = true) :
    Listed (pieceWith cr hm hq x act hx).a (leaf zs) := by
  let hc := (Bool.and_eq_true_iff.mp hx).1
  let hw := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).1
  let A := x.w.dat cr hw
  have H : x.w.Fits A.S A.B := x.w.dat_fits cr hw
  have hn : ∀ y ∈ movesAt d h k x, Lift A y := by
    unfold movesAt
    split
    · rename_i hlt
      have hh := (Bool.and_eq_true_iff.mp hx).2
      rw [Item.topCheck,if_neg (Nat.not_lt.mpr hlt.le),if_neg (Ne.symm (Nat.ne_of_lt hlt))] at hh
      exact (Root.active (act hlt) H (Bool.and_eq_true_iff.mp hh).1).valid
    · intro y hy
      obtain rfl := List.mem_singleton.mp hy
      have hd := pick_eq (units_ok d)
      have hh := pick_eq (units_ok h)
      refine ⟨?_,?_,1,?_⟩
      · change Encodes (pick d (units d)) (units d)
        rw [hd]; exact units_ok d
      · change Encodes (pick h (units h)) (units h)
        rw [hh]; exact units_ok h
      · change A.Admits A (pick d (units d),1,pick h (units h))
        rw [hd,hh]; exact Datum.Admits.refl A
  obtain ⟨hlen,hcheck⟩ := pairs_ok ht
  constructor
  · change (leaf zs).length = (x.caps.map Cap.w).length
    simp [leaf,hlen]
  intro i
  have hi : i.val < x.caps.length := by
    simpa using (show i.val < (x.caps.map Cap.w).length from i.isLt)
  have hj : i.val < zs.length := hi.trans_eq hlen.symm
  let v : Fin x.caps.length := ⟨i.val,hi⟩
  let j : Fin zs.length := ⟨i.val,hj⟩
  have hv' := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).2 _ (x.caps.get_mem v)
  have hfit := (x.caps.get v).fits (A := A) cr H hv'
  have hh : (leaf zs)[i.val]! = (zs.get j).lib.lines := by
    unfold leaf
    rw [getElem!_pos _ i.val (by simpa using hj),List.getElem_map]
    rfl
  rw [hh]
  exact (zs.get j).valid cr H hfit hv hn hb (l := l) (m := x.probes) (hcheck v j rfl)

def pages (zs : List (List (Ticket d))) : Book := zs.flatMap leaf

theorem listBatch (ctx : Context s cs M m ts q) (l : Rays) (h k : ℕ) (xs : List Item)
    (hx : (xs.all fun x => x.check n h k cs M m l) = true)
    (hb : Nat.card (Third.Wide.parent s) ≤ b)
    (zs : List (List (Ticket d))) (ht : pairsOk (checkPage e h k b cs M l) xs zs = true) :
    Listed (batch ctx l h k xs hx).a (pages zs) := by
  induction xs generalizing zs with
  | nil =>
    cases zs with
    | nil => exact ⟨rfl,fun i => Fin.elim0 i⟩
    | cons => contradiction
  | cons x xs ih =>
    cases zs with
    | nil => contradiction
    | cons z zs =>
      obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp ht
      exact Listed.append (listPiece ctx.cross ctx.masks ctx.quad x (fun _ => ctx.moves)
        (Bool.and_eq_true_iff.mp hx).1 ctx.moves.valid hb z h0)
        (ih (Bool.and_eq_true_iff.mp hx).2 zs h1)

#print axioms listPiece
#print axioms listBatch
end Gruppen2048.Binary.Fourth.Layer.Orb
