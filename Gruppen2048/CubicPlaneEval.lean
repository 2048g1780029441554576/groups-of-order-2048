module

public import Gruppen2048.CubicPlaneBits

/-! Eine ausführbare Doppelsumme für die Fixpunkte des zweiten Rangs.
Bei Multiplizität null entfällt die Rangberechnung. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Plane

open Pairing

variable {d m : ℕ} {P : First d} {ps : Places} {gs : List ℕ}

def times (n v : ℕ) := if n = 0 then 0 else n*v

theorem times_eq (n v : ℕ) : times n v = n*v := by
  unfold times
  split
  · subst n
    rw [zero_mul]
  · rfl

def entry (d m : ℕ) (ps : Places) (gs : List ℕ) (l g : ℕ) : ℕ :=
  times (pureBits d gs l g) (weightBits m ps gs (pureWords d ps l) (pureWords d ps g)) +
  3 * times (mixedBits d gs l g) (weightBits m ps gs (supportWords d ps l) (supportWords d ps g))

theorem entry_eq (hp : GoodPlaces d m ps) (hg : DualColumns P gs) (l g : Covec d) :
    entry d m ps gs (covecCode l) (covecCode g) = amount P l g := by
  rw [entry,times_eq,times_eq,pureBits_eq hg,mixedBits_eq hg,weightBits_pure hp hg,
    weightBits_mixed hp hg]
  rfl

def row (d m : ℕ) (ps : Places) (gs : List ℕ) (l : ℕ) : ℕ :=
  ((List.range (2^d)).map (entry d m ps gs l)).sum

def full (d m : ℕ) (ps : Places) (gs : List ℕ) : ℕ :=
  ((List.range (2^d)).map (row d m ps gs)).sum

theorem full_eq (hp : GoodPlaces d m ps) (hg : DualColumns P gs) :
    full d m ps gs = 6 * Intrinsic.higherSum 2 P := by
  let := Fintype.ofEquiv _ (covecEquiv d).symm
  rw [full,codeSum,higher_pairs]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [row,codeSum]
  exact Finset.sum_congr rfl fun g _ => entry_eq hp hg l g

end Gruppen2048.Binary.Third.Plane
