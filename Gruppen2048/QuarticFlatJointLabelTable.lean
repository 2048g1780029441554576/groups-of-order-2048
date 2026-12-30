module

public import Gruppen2048.QuarticFlatJointLabelMotion
public import Gruppen2048.QuarticFlatJointOrbit

/-! A checked orbit forest together with the root values determines the whole label sum. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Incidence

variable {d r k : ℕ} {g P : BasisChange d} {C C' : Covec d} {X X' : Floor d r}
    {K K' B : BasisChange k} {M M' : Marks d k} {Q Q' : Rows d k}

open Third.Pairing

variable {i : Fin d} {z : ℕ} {gs as : List ℕ}

variable {m : ℕ} {ps : Places} {f f' : Flags g r} {js js' : List ℕ}
    {J J' : Submodule F (Covec d)}

open Gruppen2048.Chain.Forest

structure Plan where
  pivot : ℕ
  basis : List ℕ
  motions : List MovePair
  trees : List (ℕ × Tr)

def Plan.check (plan : Plan) (d r k c : ℕ) (gs js as : List ℕ) :=
  c.testBit plan.pivot &&
    solved (k*(d+1)) (rollCols d k c plan.pivot gs as) plan.basis &&
    plan.motions.all (goodMotion d r k c gs js as) &&
    Gruppen2048.Chain.Forest.check (fun j => moveWord d k c plan.pivot plan.motions[j]!)
      plan.motions.length plan.trees (generated plan.basis)

theorem table_value (hp : GoodPlaces d m ps) (hg : DualColumns g gs)
    (hj : Span (Code.coordinates d) (factorSpace f) js) (ha : Encodes (Code.dual K) as)
    {pos neg : List TestWord} (hs : checkSieve k as pos neg = true)
    (plan : Plan) (h : plan.check d r k (covecCode f.val.1) gs js as = true)
    {xs vs : List ℕ} (ht : plan.trees.map Prod.fst = xs)
    (hv : Batch d m r k ps gs (covecCode f.val.1) js as pos neg xs vs) :
    labels g f.val.1 f.val.2 K = 2^k * total plan.trees vs := by
  simp only [Plan.check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨hi,hb⟩,hm⟩,hc⟩ := h
  obtain ⟨i,hi,hw⟩ := pivot_ok hi
  rw [← hi] at hb hc
  obtain ⟨hn,hcard,he⟩ := label_solved hg ha hb
  have hh := product_span hp f.val.1 hj
  rw [factors_image] at hh
  rw [labels_canonical hw f.property.2.1]
  unfold Batch at hv
  rw [← hv,← ht]
  apply congrArg (2^k * ·)
  refine orbit_tally labelWord hn hcard (fun a x y hx hy =>
    unpack_inj hx.1 hy.1 (hx.2.symm.trans hy.2)) he hc _ _ ?_ ?_
  · intro v x hx
    exact (cell_eq hp hg f.property.1 f.property.2.2.1 f.property.2.2.2 ha
      (by simp [blocks]) (blocks_ok hx.2.symm) hh hs).symm
  intro j hj' v x hx
  have hm' : plan.motions[j]! ∈ plan.motions := by
    rw [getElem!_pos plan.motions j hj']
    exact List.getElem_mem _
  exact label_motion hg ha hj hw (List.all_eq_true.mp hm _ hm') v hx

set_option Elab.async false in
#print axioms table_value

end Gruppen2048.Binary.Fourth.Flat.Joint
