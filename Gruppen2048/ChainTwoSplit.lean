module

public import Gruppen2048.ChainTwoAxis
public import Gruppen2048.FlatPlane

/-! # Die beiden letzten Schichten als vertauschte Achsen

G hat Fall II, Pₘ/Pₘ₊₁ und Pₘ₊₁ haben Ordnung zwei. G ist durch Q = G/Pₘ, einen Charakter und einen skalaren Kozykel auf dessen Kern bestimmt. -/

@[expose] public section

namespace Gruppen2048.Chain.Two

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Flat

open scoped commutatorElement

variable {G H : Type} [Group G] [Group H] {m : ℕ}

/-- Die beiden letzten Schichten sind eindimensional, Quadrate überspringen eine Schicht. -/
structure Ends (G : Type) [Group G] (m : ℕ) : Prop where
  two : 2 ≤ m
  skip : Skip G m
  last : Line G m
  end' : Line G (m+1)
  bot : series G (m+2) = ⊥

variable [Finite G] [Finite H]

theorem Ends.central (h : Ends G m) {v : G} (hv : v ∈ series G (m+1)) (x : G) : x * v = v * x := by
  have h1 := br_mem hv x
  rw [h.bot,Subgroup.mem_bot,commutatorElement_eq_one_iff_mul_comm] at h1
  exact h1.symm

theorem bit_of_ne {v x : G} (hv : v ∉ series G (m+1)) (h : Line G m) (hm : v ∈ series G m) (hx : x ∈ series G m) :
    x ∈ series G (m+1) ∨ v⁻¹ * x ∈ series G (m+1) := by
  by_cases h1 : x ∈ series G (m+1)
  · exact Or.inl h1
  · refine Or.inr (bit_zero.mp ?_)
    rw [h.mul (inv_mem hm) hx,bit_inv,bit_one.mpr hv,bit_one.mpr h1]; exact CharTwo.add_self_eq_zero 1

theorem Ends.axes (h : Ends G m) : ∃ (a : Base (G ⧸ series G m)) (b : a.Projection G),
    b.p = QuotientGroup.mk' (series G m) ∧ (∀ t, b.z 0 t ∈ series G (m+1)) := by
  obtain ⟨s,hs,ns⟩ := Set.not_subset.mp h.last.strict
  obtain ⟨v,hv,nv⟩ := Set.not_subset.mp h.end'.strict
  have hs : s ∈ series G m := hs
  have ns : s ∉ series G (m+1) := ns
  have hv : v ∈ series G (m+1) := hv
  have nv : v ∉ series G (m+2) := nv
  have v1 : v ≠ 1 := fun e => nv (by rw [e]; exact one_mem _)
  have hle : series G (m+1) ≤ series G m := series_antitone (Nat.le_succ m)
  have hv2 : ∀ w ∈ series G (m+1), w = 1 ∨ w = v := by
    intro w hw
    rcases bit_of_ne nv h.end' hv hw with e | e
    · left; rwa [h.bot,Subgroup.mem_bot] at e
    · right; rw [h.bot,Subgroup.mem_bot] at e; exact (inv_mul_eq_one.mp e).symm
  have ss : s*s = 1 := by
    have := h.skip s hs
    rwa [h.bot,Subgroup.mem_bot,sq] at this
  have vv : v*v = 1 := by
    rcases hv2 (v*v) (mul_mem hv hv) with e | e
    · exact e
    · exact absurd (mul_eq_left.mp e) v1
  have vs := h.central hv s
  have t1 : v * s * v = s := by rw [← vs,mul_assoc,vv,mul_one]
  have t2 : s * v * s * v = 1 := by rw [mul_assoc (s*v),mul_assoc s v,← mul_assoc v s v,t1,ss]
  let z : F → F → G := fun i t => (if i = 0 then 1 else s) * (if t = 0 then 1 else v)
  have z0 (t) : z 0 t ∈ series G (m+1) := by
    dsimp only [z]
    rw [ite_eq_left rfl,one_mul]
    split
    · exact one_mem _
    · exact hv
  have zm (i t) : z i t ∈ series G m := by
    dsimp only [z]
    refine mul_mem ?_ ?_
    · split
      · exact one_mem _
      · exact hs
    · split
      · exact one_mem _
      · exact hle hv
  have add : ∀ i j k t, z i j * z k t = z (i+k) (j+t) := by
    intro i j k t
    have e1 : (1+1 : F) = 0 := by decide
    rcases scalar_cases i with rfl | rfl <;> rcases scalar_cases j with rfl | rfl <;> rcases scalar_cases k with rfl | rfl <;>
      rcases scalar_cases t with rfl | rfl <;>
      simp [z,e1,ss,vv,mul_assoc,← vs] <;> simp [← mul_assoc,ss,vv,t1,t2]
  have inj : ∀ {i j k t}, z i j = z k t → i = k ∧ j = t := by
    have key : ∀ i t, z i t = 1 → i = 0 ∧ t = 0 := by
      intro i t hh
      rcases scalar_cases i with rfl | rfl <;> rcases scalar_cases t with rfl | rfl
      · exact ⟨rfl,rfl⟩
      · simp [z] at hh; exact absurd hh v1
      · simp [z] at hh; exact absurd (by rw [hh]; exact one_mem _) ns
      · simp only [z,one_ne_zero,ite_false] at hh
        exact absurd (by rw [eq_inv_of_mul_eq_one_left hh]; exact inv_mem hv) ns
    intro i j k t hh
    have h1 := congrArg (· * z k t) hh
    rw [add,add,CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero] at h1
    obtain ⟨e1,e2⟩ := key _ _ (h1.trans (by simp [z]))
    exact ⟨CharTwo.add_eq_zero.mp e1,CharTwo.add_eq_zero.mp e2⟩
  have cov : ∀ u ∈ series G m, ∃ i j, u = z i j := by
    intro u hu
    rcases bit_of_ne ns h.last hs hu with e | e
    · rcases hv2 u e with e | e
      · exact ⟨0,0,by simp [z,e]⟩
      · exact ⟨0,1,by simp [z,e]⟩
    · rcases hv2 _ e with e | e
      · exact ⟨1,0,by simp [z,(inv_mul_eq_one.mp e).symm]⟩
      · exact ⟨1,1,by simp [z,← e]⟩
  let c0 : G → F := fun x => bit (m+1) ⁅s,x⁆
  have cm (x y) : c0 (x*y) = c0 x + c0 y := h.end'.right s (br_mem hs x) (br_mem hs y)
  have ck (x) (hx : x ∈ series G m) : c0 x = 0 := by
    refine bit_zero.mpr ?_
    obtain ⟨i,j,rfl⟩ := cov x hx
    have e : s * z i j = z i j * s := by
      have : s = z 1 0 := by simp [z]
      rw [this,add,add,add_comm 1 i,add_comm 0 j]
    rw [commutatorElement_eq_one_iff_mul_comm.mpr e]; exact one_mem _
  have cq (x y : G) (he : (QuotientGroup.mk x : G ⧸ series G m) = QuotientGroup.mk y) : c0 x = c0 y := by
    have h1 := ck _ (QuotientGroup.eq.mp he)
    have h2 := cm x (x⁻¹*y)
    rw [h1,add_zero,mul_inv_cancel_left] at h2
    exact h2.symm
  have cc (x) : s * x = x * s * (if c0 x = 0 then 1 else v) := by
    have h1 := br_mem hs x
    have hh : s*x = ⁅s,x⁆ * (x*s) := by rw [commutatorElement_def]; group
    rw [hh]
    rcases hv2 _ h1 with e | e
    · have : c0 x = 0 := by change bit (m+1) ⁅s,x⁆ = 0; rw [e,bit_identity]
      rw [e,this,ite_eq_left rfl,one_mul,mul_one]
    · have : c0 x = 1 := by change bit (m+1) ⁅s,x⁆ = 1; rw [e]; exact bit_one.mpr nv
      rw [e,this,ite_eq_right one_ne_zero,h.central hv]
  let a : Base (G ⧸ series G m) := {
    c := Quotient.lift c0 fun x y he => cq x y (Quotient.sound he)
    mul := by rintro ⟨x⟩ ⟨y⟩; exact cm x y
    nz := by
      obtain ⟨x,hx⟩ := h.last.br_out h.end' h.skip hs ns
      exact ⟨QuotientGroup.mk x,bit_one.mpr hx⟩ }
  have hflip : ∀ x i j, x * z i j = z i (j + c0 x * i) * x := by
    intro x i j
    have hv' (t : F) : x * z 0 t = z 0 t * x := h.central (z0 t) x
    have e3 (t : F) : z 1 t = z 1 0 * z 0 t := by rw [add,add_zero,zero_add]
    rcases scalar_cases i with rfl | rfl
    · rw [mul_zero,add_zero]; exact hv' j
    · have e1 : z 1 0 = s := by simp [z]
      have e2 : (if c0 x = 0 then 1 else v) = z 0 (c0 x) := by simp [z]
      have h1 := cc x
      rw [e2,← e1] at h1
      have h2 : x * z 1 0 = z 1 0 * z 0 (c0 x) * x := by
        have h3 := congrArg (· * z 0 (c0 x)) h1
        simp only [mul_assoc,add,add_zero] at h3
        rw [add_assoc,CharTwo.add_self_eq_zero,zero_add,hv'] at h3
        rw [mul_assoc]; exact h3.symm
      rw [mul_one,e3,← mul_assoc,h2,mul_assoc,hv',← mul_assoc,mul_assoc (z 1 0),add,zero_add,e3 (j + c0 x),add_comm j]
  exact ⟨a,⟨QuotientGroup.mk' _,QuotientGroup.mk'_surjective _,z,fun i j => (QuotientGroup.eq_one_iff _).mpr (zm i j),
    fun u hu => cov u ((QuotientGroup.eq_one_iff _).mp hu),inj,add,hflip⟩,rfl,z0⟩

/-! ## Isomorphismen -/

namespace Base

variable {Q Q' : Type} [Group Q] [Group Q'] {a : Base Q} {c : Base Q'} {b : Projection a G} {b' : Projection c H}
variable {j : Q → Q → F} {j' : Q' → Q' → F}

/-- Die Achsen liegen in den letzten beiden Schichten. -/
structure Projection.Fits (b : Projection a G) (m : ℕ) : Prop where
  ker' : b.p.ker = series G m
  tail : ∀ t, b.z 0 t ∈ series G (m+1)
  top : ∀ t, b.z 1 t ∉ series G (m+1)

omit [Finite G] [Finite H]

theorem Projection.central (b : Projection a G) (x : G) (t : F) : x * b.z 0 t = b.z 0 t * x := by rw [b.flip,mul_zero,add_zero]

theorem Projection.tail_comm (b : Projection a G) (x : G) (i j) : ⁅x,b.z i j⁆ = b.z 0 (a.c (b.p x) * i) := by
  rw [commutatorElement_def,mul_inv_eq_iff_eq_mul,mul_inv_eq_iff_eq_mul,
    b.flip,mul_assoc (b.z 0 _),b.add_right,zero_add,add_comm j]

theorem map_last (hn : b.Fits m) (hn' : b'.Fits m) (i : G ≃* H) (t : F) : i (b.z 0 t) = b'.z 0 t := by
  rcases scalar_cases t with rfl|rfl
  · rw [b.identity,b'.identity,map_one]
  have h : i (b.z 0 1) ∈ series H (m+1) := by
    rw [← series_iso i (m+1)]
    exact Subgroup.mem_map_of_mem i.toMonoidHom (hn.tail 1)
  obtain ⟨u,k,hk⟩ := b'.cover _ (show i (b.z 0 1) ∈ b'.p.ker by rw [hn'.ker']; exact series_antitone (Nat.le_succ m) h)
  have hu : u = 0 := (scalar_cases u).resolve_right (by rintro rfl; rw [hk] at h; exact hn'.top _ h)
  subst hu
  rcases scalar_cases k with rfl|rfl
  · rw [b'.identity,← map_one i] at hk
    exact absurd (b.inj ((i.injective hk).trans b.identity.symm)).2 one_ne_zero
  exact hk

theorem straighten (hn : b.Fits m) (hn' : b'.Fits m) (i : G ≃* H)   :
    ∃ k : G ≃* H, ∀ u v, k (b.z u v) = b'.z u v := by
  have h : i (b.z 1 0) ∈ series H m := by
    rw [← series_iso i m,← hn.ker']
    exact Subgroup.mem_map_of_mem i.toMonoidHom (show b.z 1 0 ∈ b.p.ker from b.ker _ _)
  obtain ⟨u,v,he⟩ := b'.cover _ (show _ ∈ b'.p.ker by rw [hn'.ker']; exact h)
  rcases scalar_cases u with rfl|rfl
  · have hh := i.injective (he.trans (map_last hn hn' i v).symm)
    exact absurd (b.inj hh).1 one_ne_zero
  obtain ⟨w,_,hw⟩ := c.cosets
  obtain ⟨x,hx⟩ := b'.surj (w v)
  let k := i.trans (MulAut.conj x)
  have hk (t) : k (b.z 0 t) = b'.z 0 t := by
    change x * i (b.z 0 t) * x⁻¹ = _
    rw [map_last hn hn',b'.central,mul_inv_cancel_right]
  have hz : k (b.z 1 0) = b'.z 1 0 := by
    change x * i (b.z 1 0) * x⁻¹ = _
    rw [he,b'.flip,hx,hw,mul_one,tensor_add_self,mul_inv_cancel_right]
  refine ⟨k,fun u t => ?_⟩
  rcases scalar_cases u with rfl|rfl
  · exact hk _
  have hh := map_mul k (b.z 1 0) (b.z 0 t)
  rwa [hz,hk,b.add,b'.add,add_zero,zero_add] at hh

theorem descend (hn : b.Fits m) (hn' : b'.Fits m) (k : G ≃* H) (hk : ∀ u v, k (b.z u v) = b'.z u v) :
    ∃ P : Q ≃* Q', (∀ x, c.c (P x) = a.c x) ∧ ∀ x, b'.p (k x) = P (b.p x) := by
  have he : b.p.ker.map k.toMonoidHom = b'.p.ker := by
    rw [hn.ker',hn'.ker',series_iso]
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

theorem related_of_iso (r : Reads b j) (r' : Reads b' j') (hn : b.Fits m) (hn' : b'.Fits m) (i : G ≃* H) : Related a c j j' := by
  obtain ⟨k,hk⟩ := straighten hn hn' i
  obtain ⟨P,hp,he⟩ := descend hn hn' k hk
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


end Base

end Gruppen2048.Chain.Two
