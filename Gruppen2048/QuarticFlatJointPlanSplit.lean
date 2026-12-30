module

public import Gruppen2048.QuarticFlatJointScore

/-! Independent checks of the masks of subforests for the largest fixed spaces. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Gruppen2048.Chain.Forest

abbrev Trees := List (ℕ × Tr)

def treeMask (mv : ℕ → ℕ → ℕ) (ts : Trees) :=
  ts.foldr (fun r a => (2^r.1 ||| mask mv r.2 r.1) ||| a) 0

theorem treeMask_append (mv : ℕ → ℕ → ℕ) (ts us : Trees) :
    treeMask mv (ts ++ us) = treeMask mv ts ||| treeMask mv us := by
  induction ts with
  | nil => exact (Nat.zero_or _).symm
  | cons t ts ih =>
    change (2^t.1 ||| mask mv t.2 t.1) ||| treeMask mv (ts ++ us) =
      (2^t.1 ||| mask mv t.2 t.1) ||| treeMask mv ts ||| treeMask mv us
    simp only [ih,Nat.or_assoc]

theorem masks_join {mv : ℕ → ℕ → ℕ} {ts us : Trees} {a b : ℕ}
    (ht : treeMask mv ts = a) (hu : treeMask mv us = b) :
    treeMask mv (ts ++ us) = a ||| b := by rw [treeMask_append,ht,hu]

def Plan.move (plan : Plan) (d k c : ℕ) (j : ℕ) := moveWord d k c plan.pivot plan.motions[j]!

def Plan.basic (plan : Plan) (d r k c : ℕ) (gs js as : List ℕ) :=
  c.testBit plan.pivot &&
    solved (k*(d+1)) (rollCols d k c plan.pivot gs as) plan.basis &&
    plan.motions.all (goodMotion d r k c gs js as) &&
    (plan.trees.all fun t => below plan.motions.length t.2) &&
    (plan.trees.map fun t => Gruppen2048.Chain.Forest.size t.2 + 1).sum == 2^plan.basis.length

theorem Plan.checked (plan : Plan) {d r k c : ℕ} {gs js as : List ℕ} {a : ℕ}
    (hb : plan.basic d r k c gs js as = true)
    (ht : treeMask (plan.move d k c) plan.trees = a)
    (hl : listMask (generated plan.basis) = a) :
    plan.check d r k c gs js as = true := by
  simp only [Plan.basic,Bool.and_eq_true,beq_iff_eq] at hb
  rw [Plan.check,Bool.and_eq_true]
  refine ⟨?_,?_⟩
  · simpa only [Bool.and_eq_true,beq_iff_eq] using hb.1.1
  rw [Gruppen2048.Chain.Forest.check,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,beq_iff_eq]
  exact ⟨hb.1.2,by simpa [generated] using hb.2,ht.trans hl.symm⟩

end Gruppen2048.Binary.Fourth.Flat.Joint
