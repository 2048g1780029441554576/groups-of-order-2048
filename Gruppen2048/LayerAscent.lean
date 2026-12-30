module

public import Gruppen2048.LayerDescent

/-! Rückrichtung und Eindeutigkeit bis auf Schnittwechsel. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Chart

open Third

variable {G H : Type} [Group G] [Group H] {d h k : ℕ} {D : Chart G H h}
    {ν : H → Vec d} {T : Vec h →ₗ[F] Vec k} {C : ActionData d h k}
    {ω : H → H → H → Vec k} {c : G → G → Vec k}
    {t : H → H → Third.Carrier T} {u : G → Third.Carrier T}

theorem Output.realize (ht : D.Output ν T C ω t)
    (hu : ∀ x, carrierProj T (u x) = D.z x) :
    ∃ c : G → G → Vec k, ∀ x y, D.core ν T C c u x y = t (D.π x) (D.π y) := by
  let v (x y : G) := t (D.π x) (D.π y) + carrierInc T (C (ν (D.π x)) (D.z y))
    + u y + u x - u (x*y)
  have he (x y) : ∃ w, carrierInc T w = v x y := by
    apply (carrier_exact T _).mp
    have hi : ∀ z, carrierProj T (carrierInc T z) = 0 := (standardLayers T).proj_inc
    unfold v
    rw [map_sub,map_add,map_add,map_add,ht.proj,hi,hu,hu,hu,D.z_mul]
    abel
  choose c hc using he
  refine ⟨c,fun x y => ?_⟩
  rw [core,hc]
  unfold v
  abel

theorem Output.input (ht : D.Output ν T C ω t)
    (hν : ∀ x y, ν (x*y) = ν x + ν y) (h1 : ν 1 = 0)
    (h0 : u 1 = 0) (hu : ∀ x, carrierProj T (u x) = D.z x)
    (he : ∀ x y, D.core ν T C c u x y = t (D.π x) (D.π y)) :
    D.Input ν T C ω c := by
  have eq (x y) : carrierInc T (c x y) = t (D.π x) (D.π y) +
      carrierInc T (C (ν (D.π x)) (D.z y)) + u y + u x - u (x*y) := by
    rw [← he,core]
    abel
  constructor
  · constructor
    · intro x
      apply carrierInc_injective T
      simp [eq,ht.left,h0,h1]
    · intro x
      apply carrierInc_injective T
      simp [eq,ht.right,h0,D.z_one]
  · intro x y z
    have hh := D.diff_core ν T C hν c u x y z
    have hf : diff (D.core ν T C c u) x y z = diff t (D.π x) (D.π y) (D.π z) := by
      simp only [diff,he,map_mul]
    rw [hf,ht.law] at hh
    exact (add_right_cancel (carrierInc_injective T hh)).symm
  · intro z
    apply carrierInc_injective T
    rw [eq,D.ker,ht.left,h1,map_zero,LinearMap.zero_apply,map_zero,zero_add,zero_add,
      ← D.add,twice,D.zero,h0,sub_zero,← carrierInc_square,hu,D.z_j]
  · intro x z
    apply carrierInc_injective T
    rw [map_sub,eq,eq,D.ker,ht.left,ht.right,D.comm,D.z_j,h1,map_zero,
      LinearMap.zero_apply,map_zero]
    abel

theorem Output.raise (ht : D.Output ν T C ω t)
    (hν : ∀ x y, ν (x*y) = ν x + ν y) (h1 : ν 1 = 0) :
    ∃ c, D.Input ν T C ω c := by
  let u (x : G) := carrierPair T (D.z x) 0
  have hu (x) : carrierProj T (u x) = D.z x := rfl
  obtain ⟨c,hc⟩ := ht.realize hu
  exact ⟨c,ht.input hν h1 (by unfold u; rw [D.z_one]; rfl) hu hc⟩

theorem reduces (D : Chart G H h) (T : Vec h →ₗ[F] Vec k) (C : ActionData d h k)
    (hν : ∀ x y, ν (x*y) = ν x + ν y) (h1 : ν 1 = 0) (ho : Reduced ω) :
    (∃ c, D.Input ν T C ω c) ↔ ∃ t, D.Output ν T C ω t := by
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨t,_,ht,_⟩ := hc.lower ho hν h1
    exact ⟨t,ht⟩
  · rintro ⟨t,ht⟩
    exact ht.raise hν h1

theorem same_core {c' : G → G → Vec k} {u' : G → Third.Carrier T}
    (hu : ∀ x, carrierProj T (u x) = carrierProj T (u' x))
    (he : ∀ x y, D.core ν T C c u x y = D.core ν T C c' u' x y) :
    Exact (fun x y => c x y - c' x y) := by
  have hex (x) : ∃ w, carrierInc T w = u x - u' x :=
    (carrier_exact T _).mp (by rw [map_sub,hu,sub_self])
  choose b hb using hex
  refine ⟨b,fun x y => carrierInc_injective T ?_⟩
  have hh := he x y
  unfold core at hh
  rw [adjust,map_sub,map_sub,map_add,map_sub,hb,hb,hb,map_zero,← sub_self
    (carrierInc T (c' x y) + u' (x*y) - u' x - u' y - carrierInc T (C (ν (D.π x)) (D.z y)))]
  conv => rhs; lhs; rw [← hh]
  abel

#print axioms reduces

end Gruppen2048.Binary.Fourth.Layer.Chart
