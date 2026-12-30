module

public import Gruppen2048.LayerRootRowSwitchMove

/-! Blockwise certificates for the disjoint orbits of all realizable tensors. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space

open Third Third.Pairing Third.Wide Third.Support Orb Switch Eval

variable {h : ℕ} {ws : List ℕ} {gs : List Root.PQ}

structure Row where
  ix : ℕ
  key : ℕ
  rank : ℕ
  order : ℕ
  images : List ℕ

namespace Row

def test (h : ℕ) (ws : List ℕ) (gs : List Root.PQ) (x : Row) : Bool :=
  decide (x.ix < 2^ws.length ∧ x.key ≠ 0 ∧ x.key < 2^(4*h) ∧ x.rank ≤ 3) &&
  (x.key == runCols ws x.ix) && (x.rank == boundedRank h (blocks h x.key)) &&
  (gs.length == x.images.length) && x.images.contains x.ix &&
  ((x.images.filter (· == x.ix)).length == x.order) &&
  (gs.zip x.images).all fun p =>
    let z := runCols ws p.2
    decide (p.2 < 2^ws.length ∧ z < 2^(4*h)) && maps h p.1 x.key z

def bits (x : Row) := x.images.foldr (fun i a => (1 <<< i) ||| a) 0

theorem mem (x : Row) (i : ℕ) : x.bits.testBit i = true ↔ i ∈ x.images := by
  unfold bits
  induction x.images with
  | nil => simp
  | cons j l ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,ih,List.mem_cons]
    simp only [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,decide_eq_true_eq]
    rw [show j = i ↔ i = j from eq_comm]

end Row

def union (xs : List Row) := xs.foldr (fun x a => x.bits ||| a) 0

theorem covered_iff (xs : List Row) (i : ℕ) :
    (union xs).testBit i = true ↔ ∃ x ∈ xs, i ∈ x.images := by
  induction xs with
  | nil => simp [union]
  | cons x xs ih =>
    change (x.bits ||| union xs).testBit i = true ↔ _
    simp only [Nat.testBit_or,Bool.or_eq_true,Row.mem,ih,List.mem_cons]
    simp only [or_and_right,exists_or,exists_eq_left]

def isolated (xs : List Row) : Bool :=
  (xs.foldr (fun x p => (x.bits ||| p.1,p.2 && ((x.bits &&& p.1) == 0))) (0,true)).2

def apart (x y : Row) := ∀ i ∈ x.images, i ∉ y.images

theorem disjoint {xs ys : List Row} (h : union xs &&& union ys = 0)
    {x y : Row} (hx : x ∈ xs) (hy : y ∈ ys) : apart x y := by
  intro i hi hj
  have hh := congrArg (fun z : ℕ => z.testBit i) h
  simp only [Nat.testBit_and, (covered_iff xs i).mpr ⟨_,hx,hi⟩,
    (covered_iff ys i).mpr ⟨_,hy,hj⟩] at hh
  simp at hh

theorem isolated_correct {xs : List Row} (h : isolated xs = true) : xs.Pairwise apart := by
  have fst (l : List Row) :
      (l.foldr (fun x p => (x.bits ||| p.1,p.2 && ((x.bits &&& p.1) == 0))) (0,true)).1 =
        union l := by
    induction l with
    | nil => rfl
    | cons x l ih => simp only [List.foldr_cons,ih]; rfl
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    simp only [isolated,List.foldr_cons,Bool.and_eq_true,beq_iff_eq,fst] at h
    refine .cons (fun y hy => disjoint (xs := [x]) ?_ (List.mem_singleton_self x) hy) (ih h.1)
    simpa [union] using h.2

structure Certified (h : ℕ) (ws : List ℕ) (gs : List Root.PQ) (xs : List Row) (mask : ℕ) : Prop where
  checked : ∀ x ∈ xs, x.test h ws gs = true
  separated : xs.Pairwise apart
  bits : union xs = mask

namespace Certified

theorem check (h : ℕ) (ws : List ℕ) (gs : List Root.PQ) (xs : List Row) (mask : ℕ)
    (ht : (xs.all (Row.test h ws gs) && isolated xs && (union xs == mask)) = true) :
    Certified h ws gs xs mask := by
  simp only [Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ht
  exact ⟨ht.1.1,isolated_correct ht.1.2,ht.2⟩

theorem join {xs ys : List Row} {a b : ℕ}
    (x : Certified h ws gs xs a) (y : Certified h ws gs ys b) (hd : a &&& b = 0) :
    Certified h ws gs (xs ++ ys) (a ||| b) := by
  have ha := x.bits
  have hb := y.bits
  subst a b
  refine ⟨fun z hz => (List.mem_append.mp hz).elim (x.checked z) (y.checked z),
    List.pairwise_append.mpr ⟨x.separated,y.separated,fun _ hx _ hy => disjoint hd hx hy⟩,?_⟩
  clear x y hd
  induction xs with
  | nil => simp [union]
  | cons z xs ih =>
    change z.bits ||| union (xs ++ ys) = (z.bits ||| union xs) ||| union ys
    rw [ih,Nat.or_assoc]

end Certified

def live (h : ℕ) (ws : List ℕ) (i : ℕ) :=
  let z := runCols ws i
  decide (z ≠ 0 ∧ boundedRank h (blocks h z) ≤ 3)

def Scanned (h : ℕ) (ws : List ℕ) (mask a n : ℕ) :=
  ∀ i, a ≤ i → i < a+n → live h ws i = true → mask.testBit i = true

theorem scan (h : ℕ) (ws : List ℕ) (mask a n : ℕ)
    (ht : ((List.range' a n).all fun i => mask.testBit i || !(live h ws i)) = true) :
    Scanned h ws mask a n := by
  intro i hi hn hv
  have hh := List.all_eq_true.mp ht i (List.mem_range'.mpr ⟨i-a,by omega,by simp; omega⟩)
  simpa [hv] using hh

theorem merge {mask a m n : ℕ} (x : Scanned h ws mask a m)
    (y : Scanned h ws mask (a+m) n) : Scanned h ws mask a (m+n) := by
  intro i hi hn hv
  by_cases hh : i < a+m
  · exact x i hi hh hv
  · exact y i (by omega) (by omega) hv

#print axioms Certified.check
#print axioms Certified.join
#print axioms scan
#print axioms merge

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space
