module

public import Gruppen2048.LayerIncrement

/-! A certified increment already solves all the lower equations. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Pairing

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k} {x : X d e h k} {v : Sheet r}

theorem Increment.inKernel (o : Start r) (hv : Increment r x v) :
    x ∈ LinearMap.ker (equations r) := by
  obtain ⟨c,hc⟩ := vary_all o.law x.1 (hv.shifted o)
  have he (a b) : v a b = liftG r.T x.1 a.2 b.2 + carrierInc r.T (c a b) := by
    have h := congrFun (congrFun hc a) b
    simp only [vary,Pi.add_apply,add_assoc] at h
    exact (add_left_cancel h).symm
  have hi : Inflated A.s (phi r.T r.C x.1) c :=
    (vary_iff o.law _ _).mp (hc.symm ▸ hv.shifted o)
  have hm : MidInput A.s (phi r.T r.C x.1) x.2.1 x.2.2 c := by
    refine ⟨hi.toNormal,hi.law,?_,?_⟩
    · intro w
      apply carrierInc_injective r.T
      have hh := (he (firstFactor A.s w) (firstFactor A.s w)).symm.trans (hv.sq w)
      have hz : (firstFactor A.s w).2 = 0 := rfl
      simp [hz,liftG,sectionLift,bitLift_zero] at hh
      exact hh
    · intro a w
      apply carrierInc_injective r.T
      have hh := hv.skew a w
      rw [he,he] at hh
      have hz : (firstFactor A.s w).2 = 0 := rfl
      simp [hz,liftG,sectionLift,bitLift_zero,← map_sub] at hh
      exact hh
  obtain ⟨t,ht,_⟩ := hm.packed (multi_reduced (phi_tri _ _ _)) (fun _ _ => rfl) rfl
  exact (mem_equations r x).mpr ((output_iff A.s x.2.1 x.2.2 (phi_tri r.T r.C x.1)).mp ⟨t,ht⟩)

#print axioms Increment.inKernel
end Gruppen2048.Binary.Fourth.Layer
