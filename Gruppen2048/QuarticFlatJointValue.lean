module

public import Gruppen2048.QuarticFlatJointMarkSpan
public import Gruppen2048.QuarticFlatJointCheck

/-! Evaluation of a marked system by the certified bit rank and a checked sieve. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Third.Pairing Incidence

variable {d m k b r : ℕ} {ps : Places} {ts : List Test}
    {g : BasisChange d} {C : Covec d} {X : Floor d r} {K : BasisChange k} {M : Marks d k}
    {t : Term k}
    {fs as us zs ns bs : List ℕ} {x c : ℕ}

variable {hp : GoodPlaces d m ps} {gs js : List ℕ}

def amount (d m r k : ℕ) (ps : Places) (gs : List ℕ) (c : ℕ) (js as us : List ℕ)
    (xs : List TestWord) :=
  (xs.map fun u => u.2.2 * 2 ^ nullity m r k u.1.length
    (effectiveRank d m ps gs c js as us u.1 u.2.1)).sum

def cell (d m r k : ℕ) (ps : Places) (gs : List ℕ) (c : ℕ) (js as us : List ℕ)
    (pos neg : List TestWord) :=
  (amount d m r k ps gs c js as us pos - amount d m r k ps gs c js as us neg) / 2^k

theorem test_words (k : ℕ) (u : TestWord) : TermWords (testTerm k u) u.1 u.2.1 := by
  refine ⟨by simp [testTerm],fun i => ?_,rfl⟩
  change Fin (u.1.map (unpack k)).length at i
  have hi : i.val < u.1.length := by simpa using i.isLt
  change _ = (u.1.map (unpack k))[i.val]'i.isLt
  rw [List.getElem_map,getElem!_pos u.1 i.val hi]

theorem amount_eq (h : Spell hp g C X K M (coeffWords ps gs) as us (js.map (productWord ps c))
      (forSupport d m ps gs c us) c) (xs : List TestWord) :
    amount d m r k ps gs c js as us xs = rankSum g C X K M (xs.map (testTerm k)) := by
  rw [amount,rankSum,List.map_map,(coeffCodec hp).finrank_eq,Interval.finrank_vec_frames]
  apply congrArg List.sum
  refine List.map_congr_left fun u _ => ?_
  rw [effectiveRank,h.packed (test_words k u)]
  simp [testTerm]

theorem cell_eq (hp : GoodPlaces d m ps) (hg : DualColumns g gs) (hc : C ≠ 0)
    (hx : X.val ≤ products C) (hs : FloorStable g X)
    (ha : Encodes (Code.dual K) as) (hl : us.length = k)
    (hu : ∀ i : Fin k, unpack (d+1) us[i.val]! = targetMap d (M (unit i)))
    (hj : Span (coeffCodec hp) X.val (js.map (productWord ps (covecCode C))))
    {pos neg : List TestWord} (h : checkSieve k as pos neg = true) :
    cell d m r k ps gs (covecCode C) js as us pos neg = contribution g C X K M := by
  have he := spell hp hg hc ha hl hu hj
  rw [cell,amount_eq he,amount_eq he,contribution_eq hc (check_sieve ha h) hx hs]

set_option Elab.async false in
#print axioms cell_eq

end Gruppen2048.Binary.Fourth.Flat.Joint
