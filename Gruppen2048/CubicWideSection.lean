module

public import Gruppen2048.CubicWideShared

/-! A section whose addition law is a prescribed bilinear form.
Every symmetry of this form lifts to an automorphism preserving the section. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

open Layers

variable {e h : ℕ} {S : Vec e →ₗ[F] Vec h} {C : ActionData e e h}

structure Chart (S : Vec e →ₗ[F] Vec h) (C : ActionData e e h) where
  u : Vec e → Carrier S
  zero : u 0 = 0
  proj : ∀ x, (standardLayers S).proj (u x) = x
  add : ∀ x y, u x + u y = u (x+y) + (standardLayers S).inc (C x y)

theorem chart_exists (hd : ∀ v, C v v = S v) : Nonempty (Chart S C) := by
  let c : Cochain e h := fun x y => C x y - carrierTwist S x y
  have ha (x y z : Vec e) : c x y + c (x+y) z = c y z + c x (y+z) := by
    simp only [c,map_add,LinearMap.add_apply,carrierTwist_add_left,carrierTwist_add_right]
    abel
  obtain ⟨l,hl,hc⟩ := split_diagonal c
    (by intro x; simp [c,carrierTwist_zero_left])
    (by intro x; simp [c,carrierTwist_zero_right]) ha
    (by intro x; simp [c,hd,carrierTwist_self])
  refine ⟨⟨fun x => carrierPair S x (l x),?_,fun _ => rfl,?_⟩⟩
  · rw [hl]; rfl
  · intro x y
    rw [standardLayers_inc]
    apply carrier_ext
    · simp
    · simp only [carrierFibre_add,carrierFibre_pair,carrierBase_pair,carrierTwist_zero_right,add_zero]
      rw [← hc]
      unfold c
      abel

theorem Chart.transport (D : Chart S C) (Q : First e) (Z : First h)
    (hs : ∀ v, Z (S v) = S (Q v)) (hc : ∀ v w, Z (C v w) = C (Q v) (Q w)) :
    let L := standardLayers S
    ∃ f : Carrier S ≃+ Carrier S,
      (∀ z, f (L.inc z) = L.inc (Z z)) ∧ (∀ b, L.proj (f b) = Q (L.proj b)) ∧
      ∀ v, f (D.u v) = D.u (Q v) := by
  let L := standardLayers S
  obtain ⟨f,hi,hp⟩ := L.transport_kernel L Q Z hs
  have hex (v : Vec e) : ∃ z, L.inc z = D.u (Q v) - f (D.u v) := by
    apply (L.exact _).mp
    rw [map_sub,hp]
    change (standardLayers S).proj _ - Q ((standardLayers S).proj _) = 0
    rw [D.proj,D.proj,sub_self]
  choose t ht using hex
  have ha (x y : Vec e) : t (x+y) = t x + t y := by
    apply L.inj
    rw [map_add,ht,ht,ht,map_add Q]
    have h1 : D.u (Q x + Q y) = D.u (Q x) + D.u (Q y) - L.inc (C (Q x) (Q y)) :=
      eq_sub_of_add_eq (D.add _ _).symm
    have h2 : D.u (x+y) = D.u x + D.u y - L.inc (C x y) :=
      eq_sub_of_add_eq (D.add _ _).symm
    rw [h1,h2,map_sub,map_add,hi,hc]
    abel
  obtain ⟨U,hU⟩ := linear_of_additive t ha
  obtain ⟨g,gi,gp,hg⟩ := L.kernel_variation L Q Z f hi hp U
  refine ⟨g,gi,gp,fun v => ?_⟩
  rw [hg,show L.proj (D.u v) = v from D.proj _,hU,ht,add_sub_cancel]

#print axioms chart_exists
#print axioms Chart.transport

end Gruppen2048.Binary.Third.Wide
