module

public import Gruppen2048.CubicWidePullback

/-! A fixed point on the minimal support lifts over every stable
enlargement with the same changes of first and last coordinates. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Restriction

open Layers Layers.Model

variable {d e r h : ℕ} {A : Datum d r h} {D : Datum d e h}
variable (R : Restriction A D)
variable {P : First d} {Q : First e} {T : First r} {Z : First h}

def liftMap (Q : First e) (f : Carrier A.S ≃+ Carrier A.S)
    (hc : ∀ u : R.pull, R.L (Q u.val.1) = A.kernel.proj (f u.val.2)) :
    R.pull →+ R.pull where
  toFun u := ⟨(Q u.val.1,f u.val.2),hc u⟩
  map_zero' := Subtype.ext (Prod.ext (map_zero Q) (map_zero f))
  map_add' x y := Subtype.ext (Prod.ext (map_add Q x.val.1 y.val.1) (map_add f x.val.2 y.val.2))

theorem liftMap_bijective (Q : First e) (f : Carrier A.S ≃+ Carrier A.S)
    (hc : ∀ u : R.pull, R.L (Q u.val.1) = A.kernel.proj (f u.val.2)) :
    Function.Bijective (R.liftMap Q f hc) := by
  have hi : Function.Injective (R.liftMap Q f hc) := by
    intro x y he
    exact Subtype.ext (Prod.ext (Q.injective (congrArg (fun u : R.pull => u.val.1) he))
      (f.injective (congrArg (fun u : R.pull => u.val.2) he)))
  exact ⟨hi,Finite.injective_iff_surjective.mp hi⟩

theorem witness {t : Vec d → Vec d → Carrier A.S} {u : A.kernel.Law A.B t}
    (hu : Layers.Over u A.s) {f : Carrier A.S ≃+ Carrier A.S} {l : Vec d → Vec r}
    (hw : Witness u u A.s A.s P T Z f l) (hd : D.Admits D (P,Q,Z)) :
    ∃ g m, Witness (R.law hu) (R.law hu) D.s D.s P Q Z g m := by
  have ha : A.Admits A (P,T,Z) := ⟨hw.quad_eq,hw.square_eq,hw.action_eq⟩
  obtain ⟨m,h0,hm,hc⟩ := R.lift_shift ha hd l hw.cross_eq
  have he (v : R.pull) : R.L (Q v.val.1) = A.kernel.proj (f v.val.2) := by
    rw [R.intertwines ha hd,hw.proj_eq,show R.L v.val.1 = A.kernel.proj v.val.2 from v.property]
  let g := AddEquiv.ofBijective (R.liftMap Q f he) (R.liftMap_bijective Q f he)
  refine ⟨g,m,⟨⟨hd.quad_eq,hd.square_eq,hd.action_eq⟩,?_,fun _ => rfl,h0,hc,?_⟩⟩
  · intro z
    exact Subtype.ext (Prod.ext (map_zero Q) (hw.inc_eq z))
  · intro x
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change Q (cross D.s x x) = 0 + cross D.s (P x) (P x)
      rw [zero_add]
      exact hd.quad_eq x
    · change f (t x x) = A.kernel.inc (D.S (m x) + D.B (P x) (m x)) + t (P x) (P x)
      rw [R.square_eq,R.action_eq,hm]
      exact hw.diag_eq x

include R in
theorem sends {a : Forms d h} (hw : A.Sends A (P,T,Z) a a) (hd : D.Admits D (P,Q,Z)) :
    ∃ b : Forms d h, D.Sends D (P,Q,Z) b b := by
  obtain ⟨f,l,hf⟩ := hw
  obtain ⟨g,m,hg⟩ := R.witness (A.over a) hf hd
  obtain ⟨b,k,v,hk⟩ := R.standardize (A.over a)
  exact ⟨b,_,_,(hk.symm.trans hg).trans hk⟩

include R in
theorem fixed (g : A.stabilizer) (k : D.stabilizer)
    (hp : g.val.1 = k.val.1) (hz : g.val.2.2 = k.val.2.2)
    (hf : ∃ x : A.space, g • x = x) : ∃ y : D.space, k • y = y := by
  obtain ⟨x,hx⟩ := hf
  obtain ⟨a,rfl⟩ := A.point_onto x
  have ha : A.Sends A (k.val.1,g.val.2.1,k.val.2.2) a a := by
    rw [← hp,← hz]
    exact (A.smul_iff g _ _).mp hx
  obtain ⟨b,hb⟩ := R.sends ha (Q := k.val.2.1) k.property
  exact ⟨D.point b,(D.smul_iff k _ _).mpr hb⟩

#print axioms fixed

end Gruppen2048.Binary.Third.Wide.Restriction
