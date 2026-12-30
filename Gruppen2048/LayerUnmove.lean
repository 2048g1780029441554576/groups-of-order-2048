module

public import Gruppen2048.LayerLower

/-! Jeder Elternisomorphismus über der Identität auf V hat die
vorgeschriebene Form. Insbesondere enthalten die Scherspalten alle
Mehrfachbelegungen der unteren Parameter. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Layers Third.Layers.Model

variable {d e h k : ℕ} (A : Datum d e h)

theorem read_kernel (f : Third.Carrier A.S ≃+ Third.Carrier A.S)
    (hi : ∀ z, f (A.kernel.inc z) = A.kernel.inc z)
    (hp : ∀ x, A.kernel.proj (f x) = A.kernel.proj x) :
    ∃ b : Vec e →ₗ[F] Vec h, f = onKernel A b := by
  have hex (x) : ∃ v, A.kernel.inc v = f x - x := by
    apply (A.kernel.exact _).mp
    rw [map_sub,hp,sub_self]
  choose c hc using hex
  have ha (x y) : c (x+y) = c x + c y := by
    apply A.kernel.inj
    rw [hc,map_add A.kernel.inc,hc,hc,map_add f]
    abel
  have hz : c 0 = 0 := by
    apply A.kernel.inj
    rw [hc,map_zero,map_zero,sub_zero]
  have hs (x y) (he : A.kernel.proj x = A.kernel.proj y) : c x = c y := by
    obtain ⟨z,hz'⟩ := (A.kernel.exact (x-y)).mp (by rw [map_sub,he,sub_self])
    have he' : x = A.kernel.inc z + y := (sub_eq_iff_eq_add.mp hz'.symm)
    apply A.kernel.inj
    rw [hc,hc,he',map_add,hi]
    abel
  obtain ⟨b,hb⟩ := descend_linear (fun w => c (carrierPair A.S w 0)) hz
    (fun u v => by rw [← ha]; apply hs; rw [map_add]; rfl)
  refine ⟨b,AddEquiv.ext fun x => ?_⟩
  change f x = x + A.kernel.inc (b (A.kernel.proj x))
  rw [hb,hs (carrierPair A.S (A.kernel.proj x) 0) x rfl,hc,add_sub_cancel]

theorem un_diagonal (a : Vec d →ₗ[F] Vec e) (b : Vec e →ₗ[F] Vec h) (g f : Pair d → Vec h)
    (hd : ∀ x, onKernel A b (A.kernel.shifted A.start g x x) =
      A.kernel.inc (A.S (a x) + A.B x (a x)) + A.kernel.shifted A.start f x x) :
    g = f + motionMap A.s A.S A.B (b,a) := by
  let l := f + motionMap A.s A.S A.B (b,a)
  have he (x) : A.kernel.shifted A.start g x x = A.kernel.shifted A.start l x x :=
    (onKernel A b).injective ((hd x).trans (onKernel_diagonal a A b l f rfl x).symm)
  apply diag_injective
  funext x
  exact A.kernel.inj (add_left_cancel (show A.start x x + A.kernel.inc (diag g x) =
    A.start x x + A.kernel.inc (diag l x) from he x))

theorem unmove {g f : Pair d → Vec h}
    (i : Layers.Model (A.law g) ≃* Layers.Model (A.law f))
    (hi : ∀ u, (i u).val.1 = u.val.1) :
    ∃ (a : Vec d →ₗ[F] Vec e) (b : Vec e →ₗ[F] Vec h) (w : Twist A.s → Vec h),
      Above (parent A g) (parent A f) i (midMove A.s a) w ∧
        (∀ v, w (firstFactor A.s v) = b v) ∧ g = f + motionMap A.s A.S A.B (b,a) := by
  obtain ⟨F0,hF⟩ := iso_kernel (A.over g) (A.over f) A.full A.full i
  obtain ⟨Z,hZ⟩ := iso_last (A.over g) (A.over f) A.full A.full i F0 hF
  obtain ⟨P,u,hu⟩ := iso_point i F0 hF
  have he : P = 1 := by
    apply LinearEquiv.ext
    intro x
    let v := Layers.Model.lift (A.law g) x
    exact (congrArg Prod.fst (hu v)).symm.trans (hi v)
  subst P
  have hz := iso_zero i 1 F0 u hu
  obtain ⟨Q,h⟩ := witness_of_coordinates (A.over g) (A.over f) hZ hz
    (iso_action i 1 F0 u hF hu) (iso_factor i 1 F0 u hu)
  have hm : A.Admits A (1,Q,Z) := ⟨h.quad_eq,h.square_eq,h.action_eq⟩
  obtain ⟨rfl,rfl⟩ := lower_unique hm (Datum.Admits.refl A)
  obtain ⟨b,rfl⟩ := read_kernel A F0 h.inc_eq h.proj_eq
  have hadd (x y) : A.kernel.proj (u (x+y)) = A.kernel.proj (u x) + A.kernel.proj (u y) := by
    have hh := h.cross_eq x y
    change cross A.s x y + _ = _ + cross A.s x y at hh
    rw [add_comm _ (cross A.s x y)] at hh
    exact add_left_cancel hh
  obtain ⟨a,ha⟩ := descend_linear (fun x => A.kernel.proj (u x)) h.zero hadd
  let D := parent A g
  let E := parent A f
  have eq (z) : i (D.j z) = E.j z :=
    (hF _).trans (congrArg (kernelElt _) (onKernel_inc A b z))
  refine ⟨a,b,fun t => E.z (i (D.s t)),⟨fun x => ?_,fun x => ?_⟩,fun v => ?_,
    un_diagonal A a b g f (fun x => by rw [ha]; exact h.diag_eq x)⟩
  · change (A.kernel.proj (i x).val.2,(i x).val.1) = (A.kernel.proj x.val.2+a x.val.1,x.val.1)
    rw [hu]
    simp only [map_add,onKernel_proj,ha]
    rfl
  · change E.z (i x) = D.z x + E.z (i (D.s (D.π x)))
    rw [← E.coord,← eq,← map_mul,D.split]
  · change carrierFibre (i (D.s (firstFactor A.s v))).val.2 = _
    rw [hu]
    change carrierFibre (onKernel A b (carrierPair A.S v 0) + u 0) = _
    rw [hz,add_zero]
    change carrierFibre (carrierPair A.S v 0 + carrierPair A.S 0 (b v)) = _
    rw [carrierFibre_add,carrierBase_pair,carrierBase_pair,carrierFibre_pair,
      carrierFibre_pair,carrierTwist_zero_right,zero_add,add_zero]

#print axioms unmove

end Gruppen2048.Binary.Fourth.Layer
