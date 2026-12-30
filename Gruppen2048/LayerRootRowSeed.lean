module

public import Gruppen2048.LayerIncCheck

/-! It suffices to check the upper cocycle law on generators in the first slot. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

theorem fromVectorUnits (p : Vec d → Prop) (h0 : p 0) (ha : ∀ x y, p x → p y → p (x+y))
    (hu : ∀ i, p (unit i)) (x : Vec d) : p x := by
  have hh (s : Finset (Fin d)) : p (∑ i ∈ s, x i • unit i) := by
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      refine ha _ _ ?_ ih
      rcases scalar_cases (x i) with hv | hv
      · rwa [hv,zero_smul]
      · rw [hv,one_smul]
        exact hu i
  exact vec_units x ▸ hh Finset.univ

theorem fromTwistUnits {s : Family d e} (p : Twist s → Prop) (h0 : p 1)
    (hm : ∀ x y, p x → p y → p (x*y))
    (hl : ∀ i, p (unit i,0)) (hr : ∀ i, p (0,unit i)) (x : Twist s) : p x := by
  have hleft (u : Vec e) : p (u,0) := by
    refine fromVectorUnits (fun w => p (w,0)) h0 ?_ hl u
    intro w v hw hv
    have hh := hm (w,0) (v,0) hw hv
    change p (w+v+cross s 0 0,(0 : Vec d)+0) at hh
    simpa [cross] using hh
  have hright (v : Vec d) : ∃ w, p (w,v) := by
    refine fromVectorUnits (fun z => ∃ w, p (w,z)) ⟨0,h0⟩ ?_ (fun i => ⟨0,hr i⟩) v
    rintro a b ⟨w,hw⟩ ⟨z,hz⟩
    exact ⟨_,hm (w,a) (z,b) hw hz⟩
  rcases x with ⟨w,v⟩
  obtain ⟨z,hz⟩ := hright v
  have hh := hm (w-z,0) (z,v) (hleft _) hz
  change p (w-z+z+cross s 0 v,(0 : Vec d)+v) at hh
  simpa [cross] using hh

def LeftLaw (r : Next A k) (t : Sheet r) (x : Twist A.s) :=
  ∀ y z, diff t x y z = carrierInc r.T (r.C x.2 (projected r t y z))

theorem leftLaw_mul {t : Sheet r} (hl : ∀ x y z, diff (projected r t) x y z = 0)
    (x y : Twist A.s) (hx : LeftLaw r t x) (hy : LeftLaw r t y) : LeftLaw r t (x*y) := by
  intro z w
  have h :
      diff t (x*y) z w =
        diff t x (y*z) w + diff t x y z + diff t y z w - diff t x y (z*w) := by
    simp only [diff,mul_assoc]
    abel
  have hu : projected r t (y*z) w + projected r t y z - projected r t y (z*w) =
      projected r t z w := by
    have hv := hl y z w
    unfold diff at hv
    rw [add_comm]
    exact sub_eq_zero.mp hv
  rw [h,hx,hx,hy,hx]
  change _ = carrierInc r.T (r.C (x.2+y.2) _)
  rw [map_add r.C,LinearMap.add_apply,map_add (carrierInc r.T)]
  rw [add_sub_right_comm,← map_add,← map_add,← map_sub,← map_sub,hu]

#print axioms fromTwistUnits
#print axioms leftLaw_mul
end Gruppen2048.Binary.Fourth.Layer
