module

public import Gruppen2048.LayerChart

/-! Der Abstieg einer normierten Kokette mit gegebenen Quadraten und
Kommutatoren auf dem zentralen Kern. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Chart

open Third

variable {G H : Type} [Group G] [Group H] {d h k : ℕ} {D : Chart G H h}
    {ν : H → Vec d} {T : Vec h →ₗ[F] Vec k} {C : ActionData d h k}
    {ω : H → H → H → Vec k} {c : G → G → Vec k}

theorem Input.gauge (hc : D.Input ν T C ω c) (ho : Reduced ω) :
    ∃ (u : G → Third.Carrier T), u 1 = 0 ∧ (∀ x, carrierProj T (u x) = D.z x) ∧
      ∀ a x, u (D.j a * x) = u (D.j a) + u x - carrierInc T (c (D.j a) x) := by
  obtain ⟨l,h0,hl⟩ := hc.on_kernel ho
  let v (a : Vec h) := carrierPair T a (l a)
  have hv (a b) : v (a+b) = v a + v b - carrierInc T (c (D.j a) (D.j b)) := by
    rw [eq_sub_iff_add_eq]
    apply carrier_ext
    · change a+b+0 = a+b
      rw [add_zero]
    · rw [carrierFibre_add,carrierFibre_add]
      change l (a+b) + c (D.j a) (D.j b) + carrierTwist T (a+b) 0 =
        l a + l b + carrierTwist T a b
      rw [carrierTwist_zero_right,add_zero,← hl]
      abel
  let u (x : G) := v (D.z x) - carrierInc T (c (D.j (D.z x)) (D.s (D.π x)))
  have hj (a) : u (D.j a) = v a := by
    simp [u,D.z_j,D.ker,D.one,hc.right]
  refine ⟨u,?_,?_,?_⟩
  · rw [← D.zero,hj]
    unfold v
    rw [h0]; rfl
  · intro x
    unfold u
    rw [map_sub,show ∀ z, carrierProj T (carrierInc T z) = 0
      from (standardLayers T).proj_inc,sub_zero]
    rfl
  · intro a x
    rw [hj]
    have he := hc.assoc (D.j a) (D.j (D.z x)) (D.s (D.π x)) (by rw [D.ker,ho.left])
    rw [D.split] at he
    unfold u
    rw [D.coord,map_mul,D.ker,one_mul,hv,D.add,
      show c (D.j a * D.j (D.z x)) (D.s (D.π x)) = _ from eq_sub_of_add_eq' he,
      map_sub,map_add]
    abel

variable {u : G → Third.Carrier T}

theorem Input.descends (hc : D.Input ν T C ω c) (ho : Reduced ω)
    (hu : ∀ a x, u (D.j a * x) = u (D.j a) + u x - carrierInc T (c (D.j a) x))
    (x y : G) : D.core ν T C c u x y = D.core ν T C c u (D.s (D.π x)) (D.s (D.π y)) := by
  have left (a x y) : D.core ν T C c u (D.j a*x) y = D.core ν T C c u x y := by
    have he := hc.assoc (D.j a) x y (by rw [D.ker,ho.left])
    rw [core,core,mul_assoc,hu,hu,map_mul,D.ker,one_mul,
      show c (D.j a*x) y = _ from eq_sub_of_add_eq' he,map_sub,map_add]
    abel
  have right (a x y) : D.core ν T C c u x (D.j a*y) = D.core ν T C c u x y := by
    have he := hc.assoc x (D.j a) y (by rw [D.ker,ho.mid])
    rw [← D.comm] at he
    have hg := hc.assoc (D.j a) x y (by rw [D.ker,ho.left])
    rw [core,core,← mul_assoc,← D.comm a x,mul_assoc,hu,hu,D.coord,
      show c x (D.j a*y) = _ from eq_sub_of_add_eq' he.symm,
      show c (D.j a*x) y = _ from eq_sub_of_add_eq' hg,
      map_add (C _),← hc.skew]
    simp only [map_sub,map_add]
    abel
  refine (congrArg (fun w => D.core ν T C c u w y) (D.split x)).symm.trans ?_
  rw [left]
  exact ((congrArg (D.core ν T C c u (D.s (D.π x))) (D.split y)).symm.trans (right _ _ _))

theorem Input.lower (hc : D.Input ν T C ω c) (ho : Reduced ω)
    (hν : ∀ x y, ν (x*y) = ν x + ν y) (h1 : ν 1 = 0) :
    ∃ (t : H → H → Third.Carrier T) (u : G → Third.Carrier T),
      D.Output ν T C ω t ∧ u 1 = 0 ∧ (∀ x, carrierProj T (u x) = D.z x) ∧
      ∀ x y, D.core ν T C c u x y = t (D.π x) (D.π y) := by
  obtain ⟨u,h0,hp,hu⟩ := hc.gauge ho
  let t (a b : H) := D.core ν T C c u (D.s a) (D.s b)
  have he (x y : G) : D.core ν T C c u x y = t (D.π x) (D.π y) := hc.descends ho hu x y
  refine ⟨t,u,⟨⟨?_,?_⟩,?_,?_⟩,h0,hp,he⟩
  · intro x
    simp [t,core,D.one,hc.left,h0,h1]
  · intro x
    simp [t,core,D.one,hc.right,h0,D.z_one]
  · intro x y
    have hi : ∀ z, carrierProj T (carrierInc T z) = 0 := (standardLayers T).proj_inc
    simp only [t,core,map_sub,map_add,hi,hp,D.norm,zero_add,sub_zero,factor]
  · intro x y z
    have hh := D.diff_core ν T C hν c u (D.s x) (D.s y) (D.s z)
    rw [hc.law] at hh
    simpa only [diff,he,map_mul,D.sec] using hh

end Gruppen2048.Binary.Fourth.Layer.Chart
