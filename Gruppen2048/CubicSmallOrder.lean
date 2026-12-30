module

public import Gruppen2048.CubicSmallTotals

/-! A structurally recursive permutation check. The depth and the
comparison affect the order, never the multiset of rows. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small

abbrev RowList := List (List ℕ)

def before : List ℕ → List ℕ → Bool
  | [], _ => true
  | _::_, [] => false
  | x::xs, y::ys => if Nat.beq x y then before xs ys else Nat.blt x y

def weave : ℕ → RowList → RowList → RowList
  | 0, a, b => a ++ b
  | _+1, [], b => b
  | _+1, a, [] => a
  | n+1, x::a, y::b =>
    if before x y then x :: weave n a (y::b) else y :: weave n (x::a) b

theorem weave_perm (n : ℕ) (a b : RowList) : (weave n a b).Perm (a++b) := by
  induction n generalizing a b with
  | zero => rw [weave]
  | succ n ih =>
    cases a with
    | nil => simp [weave]
    | cons x a =>
      cases b with
      | nil => simp [weave]
      | cons y b =>
        rw [weave]
        split
        · exact (ih a (y::b)).cons x
        · exact ((ih (x::a) b).cons y).trans List.perm_middle.symm

def orderRows : ℕ → RowList → RowList
  | 0, a => a
  | _+1, [] => []
  | _+1, [x] => [x]
  | n+1, x::y::xs =>
    let a := x::y::xs
    let k := a.length / 2
    weave a.length (orderRows n (a.take k)) (orderRows n (a.drop k))

theorem order_perm (n : ℕ) (a : RowList) : (orderRows n a).Perm a := by
  induction n generalizing a with
  | zero => rw [orderRows]
  | succ n ih =>
    match a with
    | [] => rw [orderRows]
    | [x] => rw [orderRows]
    | x::y::xs =>
      rw [orderRows]
      refine (weave_perm _ _ _).trans (((ih _).append (ih _)).trans ?_)
      rw [List.take_append_drop]

def ordered (rs : RowList) := orderRows 13 rs

theorem rearrange (a b : RowList) (he : ordered a = ordered b) : a.Perm b := by
  have ha : (ordered a).Perm a := order_perm _ _
  rw [he] at ha
  exact ha.symm.trans (order_perm _ _)

def tag (i : ℕ) (x : List ℕ) := x.sum.testBit i

def leftRows (i : ℕ) (xs : RowList) := xs.filter (tag i)
def rightRows (i : ℕ) (xs : RowList) := xs.filter fun x => !tag i x

theorem unite (i : ℕ) {a b : RowList} (hl : (leftRows i a).Perm (leftRows i b))
    (hr : (rightRows i a).Perm (rightRows i b)) : a.Perm b :=
  (List.filter_append_perm (tag i) a).symm.trans
    ((hl.append hr).trans (List.filter_append_perm (tag i) b))

#print axioms rearrange

end Gruppen2048.Binary.Third.Small
