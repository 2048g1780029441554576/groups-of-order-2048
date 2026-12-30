module

public import Gruppen2048.CubicMomentList

/-! A structurally recursive ordering function for kernel reduction.
Only preservation of the multiset is used by the verifier. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root

def combine : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | n+1, x::xs, y::ys =>
    if Nat.ble x y then x :: combine n xs (y::ys) else y :: combine n (x::xs) ys

theorem combine_perm (n : ℕ) (xs ys : List ℕ) : List.Perm (combine n xs ys) (xs ++ ys) := by
  induction n generalizing xs ys with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    cases xs with
    | nil => simp [combine]
    | cons x xs =>
      cases ys with
      | nil => simp [combine]
      | cons y ys =>
        rw [combine]
        split
        · exact (ih _ _).cons _
        · exact ((ih _ _).cons _).trans List.perm_middle.symm

def order : ℕ → List ℕ → List ℕ
  | 0, xs => xs
  | _+1, [] => []
  | _+1, [x] => [x]
  | n+1, x::y::xs =>
    let l := x::y::xs
    let m := l.length / 2
    combine l.length (order n (l.take m)) (order n (l.drop m))

theorem order_perm (n : ℕ) (xs : List ℕ) : List.Perm (order n xs) xs := by
  induction n generalizing xs with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    match xs with
    | [] => exact List.Perm.refl _
    | [_] => exact List.Perm.refl _
    | x::y::ys =>
      rw [order]
      apply (combine_perm ..).trans
      apply ((ih _).append (ih _)).trans
      rw [List.take_append_drop]

theorem trial : Third.Moment.ascending (order 24 [11,5,7,0,9,8,2]) = true := by decide +kernel

#print axioms order_perm

end Gruppen2048.Binary.Fourth.Layer.Root
