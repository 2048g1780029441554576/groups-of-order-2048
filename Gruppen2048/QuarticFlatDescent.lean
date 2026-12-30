module

public import Gruppen2048.QuarticFlatTail
public import Gruppen2048.QuarticFlatInflate

/-! Clear a possible shear of the last axes by inner conjugation before taking the quotient. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base

open Third

open scoped commutatorElement

variable {d e : ℕ} {a : Base d e} {G H : Type} [Group G] [Group H]
variable {c : Base d e} {b : Projection a G} {b' : Projection c H}
variable {j : a.Q → a.Q → F} {j' : c.Q → c.Q → F}

variable (r : Reads b j) (r' : Reads b' j') (hn : a.Strong j) (hn' : c.Strong j')

include r hn in
theorem map_last (i : G ≃* H) (t : F) : i (b.z 0 t) = b'.z 0 t := by
  rcases scalar_cases t with rfl|rfl
  · rw [b.identity,b'.identity,map_one]
  have h : i (b.z 0 1) ∈ series H 3 := by
    rw [← series_iso i 3]
    exact Subgroup.mem_map_of_mem i.toMonoidHom (b.last r hn 1)
  obtain ⟨k,hk⟩ := b'.tail_last h
  rcases scalar_cases k with rfl|rfl
  · rw [b'.identity,← map_one i] at hk
    exact absurd (b.inj ((i.injective hk).trans b.identity.symm)).2 one_ne_zero
  exact hk

include r hn in
theorem straighten (i : G ≃* H) (b' : Projection c H) :
    ∃ k : G ≃* H, ∀ u v, k (b.z u v) = b'.z u v := by
  have h : i (b.z 1 0) ∈ series H 2 := by
    rw [← series_iso i 2,← b.kernel r hn]
    exact Subgroup.mem_map_of_mem i.toMonoidHom (show b.z 1 0 ∈ b.p.ker from b.ker _ _)
  obtain ⟨u,v,he⟩ := b'.cover _ (b'.upper h)
  rcases scalar_cases u with rfl|rfl
  · have hh := i.injective (he.trans (map_last (b' := b') r hn i v).symm)
    exact absurd (b.inj hh).1 one_ne_zero
  obtain ⟨w,_,hw⟩ := c.cosets
  obtain ⟨x,hx⟩ := b'.surj (w v)
  let k := i.trans (MulAut.conj x)
  have hk (t) : k (b.z 0 t) = b'.z 0 t := by
    change x * i (b.z 0 t) * x⁻¹ = _
    rw [map_last (b' := b') r hn,b'.central,mul_inv_cancel_right]
  have hz : k (b.z 1 0) = b'.z 1 0 := by
    change x * i (b.z 1 0) * x⁻¹ = _
    rw [he,b'.flip,hx,hw,mul_one,tensor_add_self,mul_inv_cancel_right]
  refine ⟨k,fun u t => ?_⟩
  rcases scalar_cases u with rfl|rfl
  · exact hk _
  have hh := map_mul k (b.z 1 0) (b.z 0 t)
  rwa [hz,hk,b.add,b'.add,add_zero,zero_add] at hh

include r r' hn hn' in
theorem descend (k : G ≃* H) (hk : ∀ u v, k (b.z u v) = b'.z u v) :
    ∃ P : a.Q ≃* c.Q, (∀ x, c.c (P x) = a.c x) ∧ ∀ x, b'.p (k x) = P (b.p x) := by
  have he : b.p.ker.map k.toMonoidHom = b'.p.ker := by
    rw [b.kernel r hn,b'.kernel r' hn',series_iso]
  let f := QuotientGroup.quotientKerEquivOfSurjective b.p b.surj
  let g := QuotientGroup.quotientKerEquivOfSurjective b'.p b'.surj
  let P := f.symm.trans ((QuotientGroup.congr _ _ k he).trans g)
  have hp (x : G) : b'.p (k x) = P (b.p x) := by
    change b'.p (k x) = P (f (QuotientGroup.mk' _ x))
    unfold P
    rw [MulEquiv.trans_apply,f.symm_apply_apply]
    rfl
  refine ⟨P,fun x => ?_,hp⟩
  obtain ⟨y,rfl⟩ := b.surj x
  have hc := map_commutatorElement k y (b.z 1 0)
  rw [b.tail_comm,hk,hk,b'.tail_comm,hp,mul_one,mul_one] at hc
  exact (b'.inj hc).2.symm

include r r' hn hn' in
theorem related_of_iso (i : G ≃* H) : Related a c j j' := by
  obtain ⟨k,hk⟩ := straighten r hn i b'
  obtain ⟨P,hp,he⟩ := descend r r' hn hn' k hk
  have h (x) := b'.fibres (x := k (r.f x)) (y := r'.f (P x)) (by rw [he,r.proj,r'.proj])
  choose z f hf using h
  refine ⟨P,f,hp,?_,?_⟩
  · have hh := hf 1
    rw [r.one,map_one,map_one,r'.one,mul_one] at hh
    exact (b'.inj (hh.symm.trans b'.identity.symm)).2
  · intro x y hx hy
    obtain ⟨u,hu⟩ := r.mul x y hx hy
    obtain ⟨v,hv⟩ := r'.mul (P x) (P y) (by rw [hp,hx]) (by rw [hp,hy])
    have hh := map_mul k (r.f x) (r.f y)
    rw [hu,map_mul,hk,hf,hf,hf,map_mul,mul_assoc (b'.z (z x) _),
      b'.pass (r'.f _) (by rw [r'.proj,hp,hx]),hv,b'.add_right,b'.add_right,b'.add_right] at hh
    simpa only [add_assoc] using (b'.inj (mul_right_cancel hh)).2

end Gruppen2048.Binary.Fourth.Flat.Base
