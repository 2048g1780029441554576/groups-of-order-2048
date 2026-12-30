module

public import Gruppen2048.LayerBigSelect
public import Gruppen2048.LayerRootBatch

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Big

open Third Third.Pairing Third.Wide Third.Witness Third.Support Third.Moment Orb Root

set_option maxHeartbeats 1500000

variable {r n d e h k m : ℕ} {s : Family (r+n) e} {cs : List (List ℕ)} {M : List PQ}
  {l : Rays} {ms : Masks e (r+n)} {ts : Fin m → Sample} {q : Vec (r+n) → Vec e}

structure Node (r n : ℕ) where
  w : Wire
  dim : ℕ
  caps : List (Cap × Shape r n)
  active : List PQ
  probes : Rays

def Node.item (x : Node r n) : Item :=
  ⟨x.w,x.dim,x.caps.map Prod.fst,x.active,x.probes⟩

def Node.cols (x : Node r n) : Book := x.caps.map (fun p => p.2.lines)

def Node.check (x : Node r n) (m h k : ℕ) (cs : List (List ℕ)) (M : List PQ)
    (ms : Masks e (r+n)) (l : Rays) :=
  x.item.check m h k cs M ms l &&
    (x.caps.isEmpty || certifies (r+n) e h x.w l M x.active) &&
    x.caps.all (fun z => select r n h k z.1.w x.probes x.active z.2.cols)

theorem Node.listed (ctx : Context s cs M ms ts q) (sc : Scope r n s M)
    (x : Node r n) (hx : x.check m h k cs M ms l = true) :
    Listed (Root.piece ctx x.item (l := l) (h := h) (k := k)
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hx).1).1).a x.cols := by
  have hh := (Bool.and_eq_true_iff.mp hx).1
  have hc := (Bool.and_eq_true_iff.mp hh).1
  have hc' := (Bool.and_eq_true_iff.mp hc).1
  have hw := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc').1).1
  let A := x.w.dat ctx.cross hw
  have H := x.w.dat_fits ctx.cross hw
  constructor
  · change x.cols.length = (x.item.caps.map Cap.w).length
    simp [cols,item]
  intro i
  let j : Fin x.caps.length := ⟨i.val,by
    have hi : i.val < (x.item.caps.map Cap.w).length := i.isLt
    simpa [item] using hi⟩
  have hj : i.val < x.caps.length := j.isLt
  let u : Fin x.item.caps.length := ⟨i.val,by simpa [item] using hj⟩
  have he : x.item.caps.get u = (x.caps.get j).1 := by simp [item,u,j]
  have hv := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc').2 _ (x.item.caps.get_mem u)
  let b := (x.item.caps.get u).next (A := A) ctx.cross H hv
  have hg := (x.item.caps.get u).fits (A := A) ctx.cross H hv
  have hz : certifies (r+n) e h x.w l M x.active = true := by
    rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp hh).2 with ho|ho
    · have hnil := List.isEmpty_iff.mp ho
      exact False.elim ((Nat.ne_of_gt (Nat.zero_lt_of_lt hj)) (congrArg List.length hnil))
    · exact ho
  have ht := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hx).2 _ (x.caps.get_mem j)
  rw [← he] at ht
  have hl : x.cols[i.val]! = (x.caps.get j).2.lines := by
    rw [getElem!_pos _ _ (by simpa [cols] using hj)]
    simp [cols,j]
  rw [hl]
  exact (x.caps.get j).2.ok (stab ⟨A,b⟩) (selected (A := A) (b := b) sc H hg hz ht)

structure Slice (s : Family d e) (h k : ℕ) extends Segment s h k where
  cols : Book
  listed : Listed a cols

def Slice.join {s : Family d e} (x y : Slice s h k) : Slice s h k where
  toSegment := x.toSegment.join y.toSegment
  cols := x.cols ++ y.cols
  listed := x.listed.append y.listed

noncomputable def collect (ctx : Context s cs M ms ts q) (sc : Scope r n s M)
    (l : Rays) (h k : ℕ) :
    (xs : List (Node r n)) → (xs.all fun x => x.check m h k cs M ms l) = true → Slice s h k
  | [], _ => ⟨Segment.start s h k,[],rfl,fun i => i.elim0⟩
  | x :: xs, hx =>
    let ht := (Bool.and_eq_true_iff.mp hx).1
    let a : Slice s h k := ⟨Root.piece ctx x.item (l := l)
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ht).1).1,x.cols,
      x.listed ctx sc ht⟩
    a.join (collect ctx sc l h k xs (Bool.and_eq_true_iff.mp hx).2)

#print axioms Node.listed
#print axioms collect

end Gruppen2048.Binary.Fourth.Layer.Big
