module

public import Gruppen2048.LayerPullLaw

/-! Die vorgegebenen Scherungen V → W und W → Z lassen sich beim
passenden Unterschied der quadratischen Spalten gemeinsam heben. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Layers Third.Layers.Model

variable {d e h : ℕ} (s : Family d e) (a : Vec d →ₗ[F] Vec e)

def midMove : Twist s ≃* Twist s where
  toFun x := (x.1 + a x.2,x.2)
  invFun x := (x.1 + a x.2,x.2)
  left_inv x := Prod.ext (by change x.1+a x.2+a x.2 = _; rw [add_assoc,twice,add_zero]) rfl
  right_inv x := Prod.ext (by change x.1+a x.2+a x.2 = _; rw [add_assoc,twice,add_zero]) rfl
  map_mul' x y := by
    refine Prod.ext ?_ rfl
    change x.1+y.1+cross s x.2 y.2+a (x.2+y.2) = x.1+a x.2+(y.1+a y.2)+cross s x.2 y.2
    rw [map_add]
    abel

theorem midMove_apply (x : Twist s) : midMove s a x = firstFactor s (a x.2) * x := by
  change (x.1+a x.2,x.2) = (a x.2+x.1+cross s 0 x.2,0+x.2)
  simp [cross,add_comm]

theorem midMove_fst (v : Vec e) : midMove s a (firstFactor s v) = firstFactor s v := by
  change (v+a 0,(0 : Vec d)) = (v,0)
  rw [map_zero,add_zero]

variable (A : Datum d e h) (b : Vec e →ₗ[F] Vec h)

def onKernel : Third.Carrier A.S ≃+ Third.Carrier A.S where
  toFun x := x + A.kernel.inc (b (A.kernel.proj x))
  invFun x := x - A.kernel.inc (b (A.kernel.proj x))
  left_inv x := by simp only [map_add,A.kernel.proj_inc,add_zero,add_sub_cancel_right]
  right_inv x := by simp only [map_sub,A.kernel.proj_inc,sub_zero,sub_add_cancel]
  map_add' x y := by simp only [map_add]; abel

theorem onKernel_proj (x) : A.kernel.proj (onKernel A b x) = A.kernel.proj x := by
  change A.kernel.proj (x + A.kernel.inc _) = _
  rw [map_add,A.kernel.proj_inc,add_zero]

theorem onKernel_inc (z) : onKernel A b (A.kernel.inc z) = A.kernel.inc z := by
  change A.kernel.inc z + A.kernel.inc (b (A.kernel.proj (A.kernel.inc z))) = _
  rw [A.kernel.proj_inc,map_zero,map_zero,add_zero]

theorem onKernel_diagonal (g f : Pair d → Vec h)
    (hg : g = f + motionMap A.s A.S A.B (b,a)) (x : Vec d) :
    onKernel A b (A.kernel.shifted A.start g x x) =
      A.kernel.inc (A.S (a x) + A.B x (a x)) + A.kernel.shifted A.start f x x := by
  change A.kernel.shifted A.start g x x + A.kernel.inc
    (b (A.kernel.proj (A.kernel.shifted A.start g x x))) = _
  rw [A.over g]
  have hl := congrArg (fun c => diag c x) hg
  rw [diag_add,diag_motionMap,motion] at hl
  change A.start x x + A.kernel.inc (diag g x) + A.kernel.inc (b (quad A.s x)) =
    _ + (A.start x x + A.kernel.inc (diag f x))
  have he := congrArg A.kernel.inc (twice (b (quad A.s x)))
  rw [map_add,map_zero] at he
  simp only [hl,map_add]
  refine Eq.trans ?_ ((congrArg (fun z => z + (A.kernel.inc (A.S (a x)) + A.kernel.inc (A.B x (a x)) +
    (A.start x x + A.kernel.inc (diag f x)))) he).trans (zero_add _))
  abel

theorem prescribed (g f : Pair d → Vec h)
    (hg : g = f + motionMap A.s A.S A.B (b,a)) :
    ∃ (i : Layers.Model (A.law g) ≃* Layers.Model (A.law f)) (w : Twist A.s → Vec h),
      Above (parent A g) (parent A f) i (midMove A.s a) w ∧
        ∀ v, w (firstFactor A.s v) = b v := by
  obtain ⟨u,h0,hu⟩ := normalized_lift A.kernel a (map_zero _)
  have hc : Intertwines (A.law g) (A.law f) 1 (onKernel A b) := by
    intro x y
    rw [onKernel_proj,onKernel_inc]
    rfl
  have hp (x y : Vec d) : A.kernel.proj (onKernel A b (A.kernel.shifted A.start g x y)) =
      A.kernel.proj (A.kernel.adjusted A.B (A.kernel.shifted A.start f) 1 u x y) := by
    rw [onKernel_proj,A.over g,proj_adjusted,hu,hu,hu,A.over f,eq_sub_iff_add_eq,map_add]
    change _ = _ + cross A.s x y
    abel
  have hd (x : Vec d) : onKernel A b (A.kernel.shifted A.start g x x) =
      A.kernel.adjusted A.B (A.kernel.shifted A.start f) 1 u x x := by
    rw [adjusted_diag _ _ _ _ _ h0,hu]
    exact onKernel_diagonal a A b g f hg x
  obtain ⟨u',hu',hz,ht⟩ := translates_corrected (A.law g) (A.law f) 1 (onKernel A b) u h0 hc hp hd
  obtain ⟨i,hi⟩ := iso_build (A.law g) (A.law f) 1 (onKernel A b) u' hc ht
  let D := parent A g
  let E := parent A f
  have eq (z) : i (D.j z) = E.j z := by
    apply val_injective
    change (i (lastElt _ z)).val = (lastElt _ z).val
    rw [hi]
    simp only [lastElt,kernelElt,val_of,hz,add_zero,onKernel_inc]
    rfl
  refine ⟨i,fun x => E.z (i (D.s x)),⟨fun x => ?_,fun x => ?_⟩,fun v => ?_⟩
  · change (A.kernel.proj (i x).val.2,(i x).val.1) = (A.kernel.proj x.val.2+a x.val.1,x.val.1)
    rw [hi]
    simp only [map_add,onKernel_proj,hu',hu]
    rfl
  · change E.z (i x) = D.z x + E.z (i (D.s (D.π x)))
    rw [← E.coord,← eq,← map_mul,D.split]
  · change carrierFibre (i (D.s (firstFactor A.s v))).val.2 = _
    rw [hi]
    change carrierFibre (onKernel A b (carrierPair A.S v 0) + u' 0) = _
    rw [hz,add_zero]
    change carrierFibre (carrierPair A.S v 0 + carrierPair A.S 0 (b v)) = _
    rw [carrierFibre_add,carrierBase_pair,carrierBase_pair,carrierFibre_pair,
      carrierFibre_pair,carrierTwist_zero_right,zero_add,add_zero]

#print axioms prescribed

end Gruppen2048.Binary.Fourth.Layer
