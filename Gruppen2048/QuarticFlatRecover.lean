module

public import Gruppen2048.QuarticFlatInduce

/-! Reading one coordinate from each conjugate gives an isomorphism to the induced model. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base

open Third

variable {d e : ℕ} {a : Base d e} {G H : Type} [Group G] [Group H]

namespace Reads

variable {b : Projection a G} {j : a.Q → a.Q → F} (r : Reads b j)

theorem coords (x : G) : ∃ t i, x = b.z i t * r.f (b.p x) := by
  obtain ⟨i,t,h⟩ := b.fibres (r.proj (b.p x)).symm
  exact ⟨t,i,h⟩

noncomputable def score (x : G) := (r.coords x).choose

theorem score_eq {x : G} {i t} (h : x = b.z i t * r.f (b.p x)) : r.score x = t := by
  obtain ⟨k,hk⟩ := (r.coords x).choose_spec
  exact (b.inj (mul_right_cancel (hk.symm.trans h))).2

theorem score_mul (x y : G) (hx : a.c (b.p x) = 0) (hy : a.c (b.p y) = 0) :
    r.score (x*y) = r.score x + r.score y + j (b.p x) (b.p y) := by
  obtain ⟨u,hu⟩ := (r.coords x).choose_spec
  obtain ⟨v,hv⟩ := (r.coords y).choose_spec
  obtain ⟨k,hk⟩ := r.mul _ _ hx hy
  apply r.score_eq (i := u+v+k)
  rw [map_mul]
  conv => lhs; rw [hu,hv]
  rw [mul_assoc,b.pass (r.f _) (by rw [r.proj,hx]),hk,b.add_right,b.add_right]
  simp only [score,add_assoc]

variable (w : Weights a)

def via (x : G) (t : F) := r.f (w.w t) * x * (r.f (w.w (t+a.c (b.p x))))⁻¹

theorem via_proj (x t) : b.p (r.via w x t) = w.step t (b.p x) := by
  rw [via,map_mul,map_mul,map_inv,r.proj,r.proj,Weights.step]

theorem via_mul (x y t) :
    r.via w (x*y) t = r.via w x t * r.via w y (t+a.c (b.p x)) := by
  simp only [via,map_mul,a.mul,add_assoc,mul_assoc,inv_mul_cancel_left]

theorem via_axis (i k t) : r.score (r.via w (b.z i k) t) = k + t*i := by
  have he : r.via w (b.z i k) t = b.z i (k+t*i) := by
    rw [via,b.ker,a.one,add_zero,b.flip,r.proj,w.val,mul_inv_cancel_right]
  apply r.score_eq (i := i)
  rw [he,b.ker,r.one,mul_one]

noncomputable def toModel (m : Recipe a) (r : Reads b m.j) : G →* m.Model where
  toFun x := ⟨b.p x,fun t => r.score (r.via m.toWeights x t)⟩
  map_one' := by
    refine Recipe.Model.ext (map_one _) fun t => ?_
    have he := r.via_axis m.toWeights 0 0 t
    rw [b.identity,mul_zero,add_zero] at he
    exact he
  map_mul' x y := by
    refine Recipe.Model.ext (map_mul _ _ _) fun t => ?_
    change r.score (r.via m.toWeights (x*y) t) = r.score (r.via m.toWeights x t) +
      r.score (r.via m.toWeights y (t+a.c (b.p x))) + m.cost (b.p x) (b.p y) t
    rw [r.via_mul,r.score_mul _ _ (by rw [r.via_proj]; exact m.inner _ _)
      (by rw [r.via_proj]; exact m.inner _ _),r.via_proj,r.via_proj]
    rfl

theorem recover (m : Recipe a) (r : Reads b m.j) :
    Nonempty (G ≃* m.Model) := by
  have hi : Function.Injective (toModel m r) := by
    rw [injective_iff_map_eq_one]
    intro x h
    obtain ⟨i,k,rfl⟩ := b.cover x (congrArg Recipe.Model.x h)
    have hh (t) : k + t*i = 0 := (r.via_axis m.toWeights i k t).symm.trans
      (congrArg (fun u : m.Model => u.u t) h)
    have hk := hh 0
    rw [zero_mul,add_zero] at hk
    have hu := hh 1
    rw [hk,zero_add,one_mul] at hu
    rw [hu,hk,b.identity]
  have hs : Function.Surjective (toModel m r) := by
    intro x
    obtain ⟨g,hg⟩ := b.surj x.x
    let y := x * (toModel m r g)⁻¹
    have hy : y.x = 1 := by
      change x.x * (b.p g)⁻¹ = 1
      rw [hg,mul_inv_cancel]
    obtain ⟨i,k,hk⟩ := m.projection.cover y hy
    refine ⟨b.z i k * g,?_⟩
    rw [map_mul,← eq_mul_inv_iff_mul_eq]
    change toModel m r (b.z i k) = y
    rw [hk]
    exact Recipe.Model.ext (b.ker i k) fun t => r.via_axis m.toWeights i k t
  exact ⟨MulEquiv.ofBijective _ ⟨hi,hs⟩⟩

end Gruppen2048.Binary.Fourth.Flat.Base.Reads
