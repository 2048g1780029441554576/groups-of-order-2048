module

public import Gruppen2048.Parent
public import Mathlib.Data.Nat.Bitwise

/-! Binäre polyzyklische Präsentationen. Das erste Bit ist der letzte
Faktor im Normalwort. Alle Relationen einer Zeile liegen im Rest der Folge. -/

@[expose] public section

namespace Gruppen2048.PC

structure Row where
  sq : ℕ
  images : List ℕ
  deriving DecidableEq, Repr

abbrev Code := List Row

/-- Wert eines Bitworts in einer beliebigen Gruppe. -/
def word {G : Type} [Group G] : List G → ℕ → G
  | [], _ => 1
  | x :: xs, n => if n.testBit 0 then word xs (n >>> 1) * x else word xs (n >>> 1)

/-- Die erste Relation ist die Quadratregel, die übrigen beschreiben
Konjugation des Rests durch das vorderste Element. -/
def Relations {G : Type} [Group G] : Code → List G → Prop
  | [], [] => True
  | r :: rs, x :: xs =>
    Relations rs xs ∧ x ^ 2 = word xs r.sq ∧
      xs.map (fun y => x * y * x⁻¹) = r.images.map (word xs)
  | _, _ => False

structure Presents {G : Type} [Group G] (rs : Code) (xs : List G) : Prop where
  rels : Relations rs xs
  bij : Function.Bijective (fun n : Fin (2 ^ rs.length) => word xs n.val)

/-- Auswertung einer Liste von Bildern mit vorgegebener Produktregel. -/
def eval (f : ℕ → ℕ → ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: xs, n => if n.testBit 0 then f (eval f xs (n >>> 1)) x else eval f xs (n >>> 1)

def mul : Code → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | r :: rs, a, b =>
    let f := mul rs
    let x := a >>> 1
    let y := b >>> 1
    let u := if a.testBit 0 then eval f r.images y else y
    let v := f x u
    Nat.bit (a.testBit 0 ^^ b.testBit 0)
      (if a.testBit 0 && b.testBit 0 then f v r.sq else v)

def Bounded : Code → Prop
  | [] => True
  | r :: rs => Bounded rs ∧ r.images.length = rs.length ∧
    r.sq < 2 ^ rs.length ∧ ∀ x ∈ r.images, x < 2 ^ rs.length

end Gruppen2048.PC
