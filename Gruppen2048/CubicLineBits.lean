module

public import Gruppen2048.CubicEvalWeight
public import Gruppen2048.CubicCovecBits
public import Gruppen2048.CubicCoeffBits

/-! Eine Zeile der numerischen Rechnung wird aus den Spalten des
dualen Operators und den Bitmustern zweier Linearformen gebildet. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

variable {d m : ℕ}

def productWord (ps : Places) (a b : ℕ) : ℕ :=
  pack (fun p => if p.1 = p.2 then a.testBit p.1 && b.testBit p.1
    else (a.testBit p.1 && b.testBit p.2) ^^ (a.testBit p.2 && b.testBit p.1)) ps

def lineWord (ps : Places) (l b : ℕ) : ℕ :=
  productWord ps b b ^^^ productWord ps l b

def coeffWords (ps : Places) (gs : List ℕ) : List ℕ :=
  ps.map (fun p => productWord ps gs[p.1]! gs[p.2]!)

def supportWords (d : ℕ) (ps : Places) (l : ℕ) : List ℕ :=
  (List.range d).map (fun i => lineWord ps l (2^i))

def deltaWords (m : ℕ) (fs : List ℕ) : List ℕ :=
  (List.range m).map (fun p => fs[p]! ^^^ 2^p)

def dualCheck (d : ℕ) (xs gs : List ℕ) : Bool :=
  gs.length == d && gs.all (fun c => decide (c < 2^d)) &&
  (List.range d).all (fun i => applyBits xs (pack (fun c => c.testBit i) gs) == 2^i)

def DualColumns (P : First d) (gs : List ℕ) : Prop :=
  gs.length = d ∧ (∀ x ∈ gs, x < 2^d) ∧
  ∀ i : Fin d, gs[i.val]! = covecCode (pullForm P (coordForm i))

def validPair (gs : List ℕ) (l b : ℕ) : Bool :=
  b != 0 && b != l && decide (b ≤ b ^^^ l) && applyBits gs l == l &&
    (applyBits gs b == b || applyBits gs b == b ^^^ l)

theorem productWord_bound {ps : Places} (h : GoodPlaces d m ps) (a b : ℕ) :
    productWord ps a b < 2^m := by
  rw [← h.1]
  exact pack_bound _ _

theorem lineWord_bound {ps : Places} (h : GoodPlaces d m ps) (a b : ℕ) :
    lineWord ps a b < 2^m :=
  Nat.xor_lt_two_pow (productWord_bound h _ _) (productWord_bound h _ _)

end Gruppen2048.Binary.Third.Pairing
