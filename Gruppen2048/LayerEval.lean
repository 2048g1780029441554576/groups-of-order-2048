module

public import Gruppen2048.BitRank

/-! Schnelle Auswertung eines quadratischen Gleichungssystems über F₂.
Die erste Spalte zu jeder Dreieckszeile wird belegt, alle übrigen
Variablen sind danach linear. Die Auswertung teilt erst nach der
Summation, auch wenn r > m ist. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Eval

def leaf (b : ℕ) (xs : List ℕ) : ℕ :=
  let t := bitRank xs
  Bool.casesOn (Nat.beq (bitRank (b::xs)) t) 0 (Nat.pow 2 (Nat.sub xs.length t))

def addRow (u : List ℕ) : List ℕ → List ℕ :=
  List.rec (fun _ => []) (fun x _ ih ys =>
    List.casesOn ys [] (fun y tail => Nat.xor x y :: ih tail)) u

def splitCount (rs : List (List ℕ)) : ℕ → List ℕ → ℕ :=
  List.rec leaf (fun row _ ih b cols =>
    List.casesOn cols 0 fun c rest =>
      Nat.add (ih b rest) (ih (Nat.xor b c) (addRow row rest))) rs

structure Code where
  m : ℕ
  r : ℕ
  b : ℕ
  cols : List ℕ
  rows : List (List ℕ)

def numerator (c : Code) := Nat.mul (Nat.pow 2 c.m) (splitCount c.rows c.b c.cols)

def value (c : Code) := Nat.div (numerator c) (Nat.pow 2 c.r)

def bounded (m : ℕ) (xs : List ℕ) := xs.all fun x => decide (x < 2^m)

def shape (m : ℕ) : List (List ℕ) → ℕ → Bool
  | [], _ => true
  | _::_, 0 => false
  | row::rs, n+1 => (row.length == n) && bounded m row && shape m rs n

def valid (c : Code) : Bool :=
  bounded c.m (c.b::c.cols) && shape c.m c.rows c.cols.length &&
    (c.r ≤ c.cols.length) && (numerator c % (2^c.r) == 0)

end Gruppen2048.Binary.Fourth.Layer.Eval
