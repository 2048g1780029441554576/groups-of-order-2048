module

public import Gruppen2048.CubicSmallOrder
public import Gruppen2048.CubicSmallVerify

/-! Check a large permutation in two bounded passes through a rectangular
array. Each cell contains the rows shared by the two indicated blocks. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Shuffle

def across (a : ℕ → ℕ → RowList) (J : List ℕ) (i : ℕ) :=
  J.flatMap (a i)

def down (a : ℕ → ℕ → RowList) (I : List ℕ) (j : ℕ) :=
  I.flatMap (fun i => a i j)

theorem exchange (a : ℕ → ℕ → RowList) (I J : List ℕ) :
    (I.flatMap (across a J)).Perm (J.flatMap (down a I)) := by
  induction I with
  | nil => simp [down]
  | cons i I ih =>
    rw [List.flatMap_cons]
    refine ((List.Perm.refl _).append ih).trans ?_
    have he : down a (i::I) = fun j => a i j ++ down a I j := by
      funext j
      simp only [down,List.flatMap_cons]
    rw [he]
    exact List.flatMap_append_perm J (a i) (down a I)

def Part (f : ℕ → RowList) (I : List ℕ) (L : RowList) : Prop := L.Perm (I.flatMap f)

variable {f : ℕ → RowList} {I J : List ℕ} {u v : RowList} {i : ℕ}

theorem one (h : u.Perm (f i)) : Part f [i] u := by
  simpa only [Part,List.flatMap_cons,List.flatMap_nil,List.append_nil] using h

theorem Part.join (h : Part f I u) (k : Part f J v) : Part f (I++J) (u++v) := by
  rw [Part,List.flatMap_append]
  exact List.Perm.append h k

theorem Part.glue {a b : List Tint.Item}
    (h : Part f I (Tint.rows a)) (k : Part f J (Tint.rows b)) :
    Part f (I++J) (Tint.rows (a++b)) := by
  rw [Tint.rows,List.map_append]
  exact h.join k

theorem finish {a : ℕ → ℕ → RowList}
    (ha : Part (across a J) I u) (hb : Part (down a I) J v) : u.Perm v :=
  List.Perm.trans ha ((exchange a I J).trans (List.Perm.symm hb))

#print axioms finish

end Gruppen2048.Binary.Third.Small.Shuffle
