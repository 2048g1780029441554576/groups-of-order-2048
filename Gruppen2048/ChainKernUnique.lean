module

public import Gruppen2048.ChainKernCode

/-! # Zwei Standardstrukturen auf demselben (Q,A)

t, a, C stimmen überein, B und b unterscheiden sich um ein ε. Dazu ein Basissatz: gemeinsam surjektive Linearformen
lassen sich zu Koordinaten ergänzen. -/

@[expose] public section

namespace Gruppen2048.Chain.Two

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Flat Gruppen2048.PC

open scoped commutatorElement

namespace Std

variable {Q : Type} [Group Q] {A : Q → F} (s s' : Std Q A)

theorem t_ne : s.t ≠ 1 := by
  intro h
  have h1 := s.k_mul 1 (one_mem _) 1 (one_mem _)
  rw [one_mul,left_eq_add,← h,s.k_t] at h1
  exact one_ne_zero h1

theorem t_eq : s'.t = s.t := (s.t_all _ s'.t_mem).resolve_left s'.t_ne

theorem z2_mem : s.z^2 ∈ series Q 1 := pow_mem_series s.z 1

theorem a_z2 : s.a (s.z^2) = 1 := by rw [s.a_sq,s.C_z,s.A_z,one_mul]

theorem act_one {w : Q} (hw : w ∈ series Q 1) (x : Q) : ⁅w,x⁆ = 1 ↔ s.a w * s.B x + s.b w * A x = 0 := by
  rw [s.act w hw x]
  split
  · simp_all
  · simp_all [s.t_ne]

theorem zero_iff {u v : F} (h : u = 0 ↔ v = 0) : u = v := by
  rcases scalar_cases u with rfl | rfl
  · exact (h.mp rfl).symm
  · exact ((scalar_cases v).resolve_left fun h0 => one_ne_zero (h.mpr h0)).symm

theorem cross {w : Q} (hw : w ∈ series Q 1) (x : Q) :
    s'.a w * s'.B x + s'.b w * A x = s.a w * s.B x + s.b w * A x :=
  zero_iff ((s'.act_one hw x).symm.trans (s.act_one hw x))

theorem a_eq {w : Q} (hw : w ∈ series Q 1) : s'.a w = s.a w := by
  obtain ⟨x,h0,h1⟩ := s.B_out
  have h2 : s'.B x = 1 := by
    have := cross s s' s.z2_mem x
    rw [h0,h1,s.a_z2,mul_zero,mul_zero,add_zero,add_zero,one_mul] at this
    refine (scalar_cases _).resolve_left fun h => ?_
    rw [h,mul_zero] at this; exact zero_ne_one this
  have := cross s s' hw x
  rwa [h0,h1,h2,mul_zero,mul_zero,add_zero,add_zero,mul_one,mul_one] at this

theorem B_low {x : Q} (hx : A x = 0) : s'.B x = s.B x := by
  have := cross s s' s.z2_mem x
  rwa [hx,a_eq s s' s.z2_mem,s.a_z2,mul_zero,mul_zero,add_zero,add_zero,one_mul,one_mul] at this

theorem hom_inv {g : Q → F} (hg : ∀ x y, g (x*y) = g x + g y) (x : Q) : g x⁻¹ = g x := by
  have h0 : g 1 = 0 := by have := hg 1 1; rwa [one_mul,left_eq_add] at this
  have := hg x x⁻¹
  rw [mul_inv_cancel,h0] at this
  exact (CharTwo.add_eq_zero.mp this.symm).symm

theorem B_eq (x : Q) : s'.B x = s.B x + s'.B s.z * A x := by
  rcases scalar_cases (A x) with h | h
  · rw [h,mul_zero,add_zero]; exact B_low s s' h
  · have h1 : A (s.z*x) = 0 := by rw [s.A_mul,s.A_z,h]; exact CharTwo.add_self_eq_zero _
    have h2 := B_low s s' h1
    rw [s'.B_mul,s.B_mul,s.B_z,zero_add] at h2
    rw [h,mul_one,← h2,add_right_comm,CharTwo.add_self_eq_zero,zero_add]

theorem b_eq {w : Q} (hw : w ∈ series Q 1) : s'.b w = s.b w + s'.B s.z * s.a w := by
  have := cross s s' hw s.z
  rw [s.A_z,s.B_z,a_eq s s' hw,mul_zero,zero_add,mul_one,mul_one] at this
  rw [← this,mul_comm (s'.B s.z),add_right_comm,CharTwo.add_self_eq_zero,zero_add]

theorem C_eq (x : Q) : s'.C x = s.C x := by
  have top {x : Q} (h : A x = 1) : s'.C x = s.C x := by
    have h1 := s'.a_sq x
    rw [a_eq s s' (show x^2 ∈ series Q 1 from pow_mem_series x 1),s.a_sq,h,mul_one,mul_one] at h1
    exact h1.symm
  rcases scalar_cases (A x) with h | h
  · have h1 : A (s.z*x) = 1 := by rw [s.A_mul,s.A_z,h,add_zero]
    have h2 := top h1
    rw [s'.C_mul,s.C_mul,top s.A_z] at h2
    exact add_left_cancel h2
  · exact top h

end Std

theorem adapt {M : Type} [AddCommGroup M] [Module F M] [Finite M] {n r : ℕ} (hc : Nat.card M = 2^n) (h : Fin r → M →ₗ[F] F)
    (hs : Function.Surjective fun (x : M) i => h i x) :
    ∃ hr : r ≤ n, ∃ E : M ≃ₗ[F] (Fin n → F), ∀ (i : Fin r) x, E x (Fin.castLE hr i) = h i x := by
  let H : M →ₗ[F] (Fin r → F) := LinearMap.pi h
  have hH : Function.Surjective H := hs
  have cF (k : ℕ) : Nat.card (Fin k → F) = 2^k := by
    rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin]; rfl
  obtain ⟨g,hg⟩ := H.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hH)
  have hg' (y) : H (g y) = y := DFunLike.congr_fun hg y
  let m := Module.finrank F (LinearMap.ker H)
  let B := (Module.finBasis F (LinearMap.ker H)).equivFun
  have hk : Nat.card (LinearMap.ker H) = 2^m := by rw [Nat.card_congr B.toEquiv,cF]
  have hn : n = r + m := by
    have h1 := Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective H.toAddMonoidHom hH).toEquiv
    have h2 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H.toAddMonoidHom.ker
    rw [h1,cF,hc] at h2
    have h3 : Nat.card H.toAddMonoidHom.ker = 2^m := hk
    rw [h3,← pow_add] at h2
    exact Nat.pow_right_injective le_rfl h2
  subst hn
  let p : M →ₗ[F] LinearMap.ker H := (LinearMap.id - g.comp H).codRestrict _ fun x => by
    rw [LinearMap.mem_ker]; simp [hg']
  let e : M →ₗ[F] (Fin (r+m) → F) := {
    toFun := fun x => Fin.append (H x) (B (p x))
    map_add' := fun x y => by
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
    map_smul' := fun c x => by
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp }
  have inj : Function.Injective e := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : H x = 0 := by
      funext i; have := congrFun hx (Fin.castAdd m i); simpa [e] using this
    have h2 : B (p x) = 0 := by
      funext i; have := congrFun hx (Fin.natAdd r i); simpa [e] using this
    have h3 : p x = 0 := B.map_eq_zero_iff.mp h2
    have h4 : x - g (H x) = 0 := congrArg Subtype.val h3
    rwa [h1,map_zero,sub_zero] at h4
  have bij : Function.Bijective e := (Nat.bijective_iff_injective_and_card _).mpr ⟨inj,by rw [hc,cF]⟩
  refine ⟨Nat.le_add_right _ _,LinearEquiv.ofBijective e bij,fun i x => ?_⟩
  change Fin.append (H x) (B (p x)) (Fin.castLE _ i) = h i x
  exact Fin.append_left (H x) (B (p x)) i

end Gruppen2048.Chain.Two
