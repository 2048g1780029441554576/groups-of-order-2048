module

public import Gruppen2048.CubicWideRank

/-! If all middle forms share the same first factor, compatibility
gives a bilinear form on the middle layer with prescribed diagonal. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

variable {d e h : ℕ} {s : Family d e}

structure Shared (s : Family d e) where
  l : Covec d
  w : Vec d →ₗ[F] Vec e
  nonzero : ∃ x, l x = 1
  onto : Function.Surjective w
  eq : ∀ x y, cross s x y = l x • w y

namespace Shared

variable (R : Shared s)

theorem quad_eq (x : Vec d) : quad s x = R.l x • R.w x := R.eq x x

theorem scalar_eq (he : 2 ≤ e) (P : First d) (Q : First e)
    (hq : ∀ x, Q (quad s x) = quad s (P x)) (x : Vec d) : R.l (P x) = R.l x := by
  have hz (y : Vec d) (hy : R.l y = 0) (hy' : R.l (P y) = 1) : R.w (P y) = 0 := by
    have hh := hq y
    rw [R.quad_eq,R.quad_eq,hy,hy',zero_smul,one_smul,map_zero] at hh
    exact hh.symm
  have imp (y : Vec d) (hy : R.l y = 0) : R.l (P y) = 0 := by
    rcases scalar_cases (R.l (P y)) with h0 | h1
    · exact h0
    have ha (z : Vec d) (hz' : R.l z = 0) : R.w (P z) = 0 := by
      rcases scalar_cases (R.l (P z)) with hp | hp
      · have hb := hz (y+z) (by rw [map_add,hy,hz',add_zero])
          (by rw [map_add,map_add,h1,hp,add_zero])
        rwa [map_add,map_add,hz y hy h1,zero_add] at hb
      · exact hz z hz' hp
    obtain ⟨t,ht⟩ := R.nonzero
    have hs : Function.Surjective (fun a : F => a • R.w (P t)) := by
      intro v
      obtain ⟨b,rfl⟩ := R.onto v
      obtain ⟨z,rfl⟩ := P.surjective b
      refine ⟨R.l z,?_⟩
      have hb := ha (z - R.l z • t) (by rw [map_sub,map_smul,ht,smul_eq_mul,mul_one,sub_self])
      rw [map_sub,map_smul,map_sub,map_smul,sub_eq_zero] at hb
      exact hb.symm
    have hc := Nat.card_le_card_of_surjective _ hs
    rw [carrier_card_vec,Nat.card_zmod] at hc
    exact False.elim ((show 2 < 2^e from lt_of_lt_of_le (by decide : 2 < 2^2)
      (Nat.pow_le_pow_right (by decide) he)).not_ge hc)
  rcases scalar_cases (R.l x) with hx | hx
  · rw [hx,imp x hx]
  · obtain ⟨t,ht⟩ := R.nonzero
    have hi (y : Vec d) (hy : R.l y = 1) : R.l (P y) = R.l (P t) := by
      have hs := imp (y-t) (by rw [map_sub,hy,ht,sub_self])
      rwa [map_sub,map_sub,sub_eq_zero] at hs
    obtain ⟨y,hy⟩ := P.surjective t
    have hb : R.l (P y) = 1 := hy ▸ ht
    rcases scalar_cases (R.l y) with h0 | h1
    · exact False.elim (zero_ne_one ((imp y h0).symm.trans hb))
    · exact (hi x hx).trans (((hi y h1).symm.trans hb).trans hx.symm)

theorem vector_eq (he : 2 ≤ e) (P : First d) (Q : First e)
    (hq : ∀ x, Q (quad s x) = quad s (P x)) (x : Vec d) : Q (R.w x) = R.w (P x) := by
  have hi (y : Vec d) (hy : R.l y = 1) : Q (R.w y) = R.w (P y) := by
    have hh := hq y
    rwa [R.quad_eq,R.quad_eq,R.scalar_eq he P Q hq,hy,one_smul,one_smul] at hh
  rcases scalar_cases (R.l x) with hx | hx
  · obtain ⟨t,ht⟩ := R.nonzero
    have hb := hi (t+x) (by rw [map_add,ht,hx,add_zero])
    rw [map_add,map_add,map_add,map_add,hi t ht] at hb
    exact add_left_cancel hb
  · exact hi x hx

variable {A : Datum d e h} (R : Shared A.s)

def adjusted : ActionData d e h := A.B + R.l.smulRight A.S

theorem adjusted_apply (x : Vec d) (v : Vec e) :
    R.adjusted x v = A.B x v + R.l x • A.S v := rfl

theorem adjusted_diag (x : Vec d) : R.adjusted x (R.w x) = A.S (R.w x) := by
  rw [adjusted_apply]
  rcases scalar_cases (R.l x) with h0 | h1
  · obtain ⟨t,ht⟩ := R.nonzero
    have hv := A.ok x t
    rw [R.eq,R.eq,R.quad_eq,h0,ht,zero_smul,one_smul,zero_add,zero_smul,map_zero,add_zero] at hv
    rw [h0,zero_smul,add_zero]
    exact (vec_eq_of_add_eq_zero hv).symm
  · have hv := A.ok x x
    rw [twice,map_zero,map_zero,zero_add,zero_add,R.quad_eq,h1,one_smul] at hv
    rw [h1,one_smul,hv,zero_add]

theorem adjusted_symm (x y : Vec d) : R.adjusted x (R.w y) = R.adjusted y (R.w x) := by
  have hh := R.adjusted_diag (x+y)
  rw [map_add,map_add,LinearMap.add_apply,map_add,map_add,R.adjusted_diag,R.adjusted_diag,
    map_add,add_add_add_comm] at hh
  apply vec_eq_of_add_eq_zero
  have : R.adjusted y (R.w x) + R.adjusted x (R.w y) = 0 := by
    apply add_left_cancel (a := A.S (R.w x))
    apply add_right_cancel (b := A.S (R.w y))
    simpa only [add_assoc,add_zero] using hh
  rwa [add_comm]

theorem form_exists : ∃ C : ActionData e e h,
    (∀ v, C v v = A.S v) ∧ (∀ x v, C (R.w x) v = R.adjusted x v) := by
  obtain ⟨j,hj⟩ := R.w.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr R.onto)
  have he (v : Vec e) : R.w (j v) = v := LinearMap.congr_fun hj v
  refine ⟨R.adjusted.comp j,?_,?_⟩
  · intro v
    simpa only [he,LinearMap.comp_apply] using R.adjusted_diag (j v)
  · intro x v
    obtain ⟨y,rfl⟩ := R.onto v
    rw [LinearMap.comp_apply,R.adjusted_symm,he,R.adjusted_symm y x]

#print axioms vector_eq
#print axioms form_exists

end Shared

end Gruppen2048.Binary.Third.Wide
