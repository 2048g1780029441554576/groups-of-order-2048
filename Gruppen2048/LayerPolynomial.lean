module

public import Gruppen2048.LayerLeaf

/-! Die diagonalfreie obere Dreiecksmatrix enthält sämtliche
gemischten Terme, auch zwischen zwei belegten Variablen. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Eval

open Third

variable {m n : ℕ} {u xs : List ℕ}

theorem addRow_cons (c d : ℕ) (u xs : List ℕ) :
    addRow (c::u) (d::xs) = (c ^^^ d)::addRow u xs := rfl

theorem addRow_length (he : u.length = xs.length) : (addRow u xs).length = xs.length := by
  induction u generalizing xs with
  | nil => cases xs <;> simp_all [addRow]
  | cons c u ih =>
    cases xs with
    | nil => simp at he
    | cons d xs => simp only [addRow_cons,List.length_cons,ih (Nat.succ.inj he)]

theorem addRow_bounded (hu : bounded m u = true) (hx : bounded m xs = true) :
    bounded m (addRow u xs) = true := by
  induction u generalizing xs with
  | nil => rfl
  | cons c u ih =>
    cases xs with
    | nil => rfl
    | cons d xs =>
      simp only [bounded,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hu hx
      rw [addRow_cons]
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Nat.xor_lt_two_pow hu.1 hx.1),
        ih hu.2 hx.2⟩

theorem col_add (he : u.length = xs.length) (i : ℕ) :
    col m (addRow u xs) i = col m u i + col m xs i := by
  induction u generalizing xs i with
  | nil =>
    cases xs with
    | nil => simp [col,addRow]
    | cons => simp at he
  | cons c u ih =>
    cases xs with
    | nil => simp at he
    | cons d xs =>
      cases i with
      | zero => simp [col,addRow_cons,unpack_xor]
      | succ i => exact ih (Nat.succ.inj he) i

theorem matrix_add (he : u.length = xs.length) (x : Vec n) :
    matrix m n (addRow u xs) x = matrix m n u x + matrix m n xs x := by
  change (∑ i, x i • col m (addRow u xs) i.val) = (∑ i, x i • col m u i.val) +
    ∑ i, x i • col m xs i.val
  simp only [col_add he,smul_add,Finset.sum_add_distrib]

theorem matrix_cons (c : ℕ) (xs : List ℕ) (x : Vec (n+1)) :
    matrix m (n+1) (c::xs) x = x 0 • unpack m c + matrix m n xs (Fin.tail x) := by
  change (∑ i, x i • col m (c::xs) i.val) = _
  rw [Fin.sum_univ_succ]
  rfl

def quadratic (m : ℕ) : List (List ℕ) → (n : ℕ) → Vec n → Vec m
  | [], _, _ => 0
  | _::_, 0, _ => 0
  | u::rs, n+1, x => x 0 • matrix m n u (Fin.tail x) + quadratic m rs n (Fin.tail x)

def eval (m : ℕ) (xs : List ℕ) (rs : List (List ℕ)) (x : Vec n) :=
  matrix m n xs x + quadratic m rs n x

theorem eval_zero (c : ℕ) (xs u : List ℕ) (rs : List (List ℕ)) (x : Vec n) :
    eval m (c::xs) (u::rs) (Fin.cons (0 : F) x) = eval m xs rs x := by
  simp [eval,matrix_cons,quadratic]

theorem eval_one (c : ℕ) (he : u.length = xs.length) (rs : List (List ℕ)) (x : Vec n) :
    eval m (c::xs) (u::rs) (Fin.cons (1 : F) x) =
      unpack m c + eval m (addRow u xs) rs x := by
  simp [eval,matrix_cons,quadratic,matrix_add he]
  abel

end Gruppen2048.Binary.Fourth.Layer.Eval
