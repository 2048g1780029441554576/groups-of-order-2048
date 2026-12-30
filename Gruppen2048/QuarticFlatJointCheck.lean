module

public import Gruppen2048.QuarticFlatJointMasks

/-! The bit check implies the exact two-kernel sieve identity. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Third.Pairing Incidence

variable {k : ℕ} {K : BasisChange k} {as : List ℕ}

abbrev TestWord := List ℕ × ℕ × ℕ

def testTerm (k : ℕ) (u : TestWord) : Term k := ⟨u.1.map (unpack k),unpack k u.2.1,u.2.2⟩

def bitHits (k p t : ℕ) (xs : List TestWord) :=
  (xs.map fun u => if u.1.all (contains k p) && contains k t u.2.1 then u.2.2 else 0).sum

def checkSieve (k : ℕ) (as : List ℕ) (pos neg : List TestWord) :=
  let ms := subMasks k
  ms.all fun p => !stableMask k as p || ms.all fun t => !nested k p t ||
    bitHits k p t pos == (if maskSize k p == 1 then maskSize k t else 0) + bitHits k p t neg

theorem bit_hits (P T : Kernel k) (xs : List TestWord) :
    bitHits k (maskOf P) (maskOf T) xs = hits P T (xs.map (testTerm k)) := by
  rw [bitHits,hits,List.map_map]
  apply congrArg List.sum
  refine List.map_congr_left fun u _ => ?_
  have h : (u.1.all (contains k (maskOf P)) && contains k (maskOf T) u.2.1) = true ↔
      Accept P T (testTerm k u) := by
    simp only [Bool.and_eq_true,List.all_eq_true,contains_mem,Accept,testTerm,List.forall_mem_map]
  by_cases e : Accept P T (testTerm k u)
  · rw [Function.comp_apply,yes e,ite_eq_left (h.mpr e)]
    rfl
  rw [Function.comp_apply,no e,ite_eq_right (mt h.mp e)]

theorem check_sieve (ha : Encodes (Code.dual K) as) {pos neg : List TestWord}
    (h : checkSieve k as pos neg = true) :
    Sieve K (pos.map (testTerm k)) (neg.map (testTerm k)) := by
  intro P T hpt hs
  have hp := List.all_eq_true.mp h _ (mask_list P)
  rw [stable_mask ha hs,Bool.not_true,Bool.false_or] at hp
  have ht := List.all_eq_true.mp hp _ (mask_list T)
  rw [nested_mask hpt,Bool.not_true,Bool.false_or,beq_iff_eq,bit_hits,bit_hits,mask_size T] at ht
  rw [ht]
  by_cases h : P = ⊥
  · rw [yes h,ite_eq_left (beq_iff_eq.mpr ((mask_bot P).mpr h))]
  rw [no h,ite_eq_right (mt (fun e => (mask_bot P).mp (beq_iff_eq.mp e)) h)]

set_option Elab.async false in
#print axioms check_sieve

end Gruppen2048.Binary.Fourth.Flat.Joint
