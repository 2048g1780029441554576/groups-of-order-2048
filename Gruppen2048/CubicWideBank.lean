module

public import Gruppen2048.CubicWideAlias
public import Gruppen2048.Substitution7

/-! Block evaluator for a sum over several invariant planes. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Two

open Pairing

abbrev Test := List ℕ × List ℕ

def trial (ts : List ℕ) (u : Test) : ℕ :=
  linearValue 56 (differences 2 28 places7 ts u.1 ++ u.2)

def run (r n : ℕ) (as cs : List ℕ) (us : List Test) (b : ℕ) : ℕ :=
  (us.map (trial (transpose 7 (Three.columns r n as cs b)))).sum

structure Cell where
  cs : List ℕ
  weight : ℕ
  ws : List ℕ
  ys : List (ℕ × ℕ)
  total : ℕ

abbrev Cell.checked (r n : ℕ) (as : List ℕ) (us : List Test) (x : Cell) :=
  ∀ y ∈ x.ys, run r n as x.cs us y.1 = y.2

abbrev Cell.covered (r n : ℕ) (as : List ℕ) (x : Cell) (xs : List Alias) :=
  Alias.Cover r n as x.cs x.ws x.ys xs ∧ Alias.total xs = x.total

abbrev Cell.valid (r n : ℕ) (as : List ℕ) (x : Cell) :=
  GoodMatrix n x.cs ∧ boundedRank (r*n) (x.ws ++ shiftWords r n as x.cs) = r*n

def Cell.result (r n : ℕ) (x : Cell) := x.weight * (2^(r*n) * x.total / 2^x.ws.length)

def Cell.key (x : Cell) := (x.cs,x.weight)

variable {r n : ℕ} {I : Type} {s : Family (r+n) 2}
  {a : I → First r} (D : BlockData s (Three.coords r n) a)

def Model (i : I) (as : List ℕ) (us : List Test) : Prop :=
  ∀ (c : First n) (cs : List ℕ), Encodes c cs → ∀ b, Alias.eval D 2 i c b = run r n as cs us b

theorem single (i : I) {as : List ℕ} {us : List Test} (ha : Encodes (a i) as)
    (hu : Model D i as us) (x : Cell) (hv : x.valid r n as)
    (hx : ∃ xs, x.covered r n as xs) (hy : x.checked r n as us) :
    x.weight * D.lowerSum 2 i (decode n x.cs) = x.result r n := by
  obtain ⟨xs,hx,ht⟩ := hx
  have hc := decode_encodes hv.1
  have he (y) (h : y ∈ x.ys) := (hu _ _ hc y.1).trans (hy _ h)
  rw [Alias.sum D 2 i _ ha hc hv.2 x.ys xs hx he,ht,Cell.result]

end Gruppen2048.Binary.Third.Wide.Two
