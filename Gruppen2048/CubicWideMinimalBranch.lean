module

public import Gruppen2048.CubicWideMinimalRoster

/-! Split expensive rejection proofs by the first target vector. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Minimal

open Pairing Witness

def branch (a b : Row) (deep : Bool) (v : ℕ) (vs : List ℕ) (w : ℕ) : Bool :=
  consistent a b deep (extend [(0,0)] v w) && possible 5 a b deep vs (extend [(0,0)] v w)

theorem split_reject {a b : Row} {deep : Bool} {v : ℕ} {vs : List ℕ}
    (h : (v::vs).all (fun u => Nat.blt u (2^5)) = true)
    (ht : (List.range 32).any (branch a b deep v vs) = false) :
    rejects 5 a b (deep,v::vs) = true := by
  change ((v::vs).all (fun u => Nat.blt u (2^5)) && !possible 5 a b deep (v::vs) [(0,0)]) = true
  rw [h,possible]
  change (true && !(List.range 32).any (branch a b deep v vs)) = true
  rw [ht]
  rfl

theorem reject_pair {x y : Entry}
    (hx : preliminary tables5 x = true) (hy : preliminary tables5 y = true)
    {t : Bool × List ℕ} (ht : rejects 5 x.row y.row t = true) : Apart x y :=
  fun _ => rejects_sound places_good5 (by decide) (prelim_row hx) (prelim_row hy) ht

end Gruppen2048.Binary.Third.Wide.Minimal
