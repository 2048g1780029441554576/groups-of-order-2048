module

public import Gruppen2048.QuarticFlatJointLaw

/-! Recovering the missing quadratic row from one transverse vector. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold

variable {d : ℕ} {C : Covec d} {t : TensorFn d} {w : Vec d}

theorem recover_add (C : Covec d) (t u : TensorFn d) (w x) :
    recover C (t+u) w x = recover C t w x + recover C u w x := by
  simp only [recover,test_add,mul_add]; abel

theorem recover_extra (hw : C w = 1) (q : Coeffs d) (x) :
    recover C (extra C q) w x = Scalar.value q x := by
  simp only [recover,test_extra,hw,mul_one,Base.Many.polar_self,zero_add,
    Base.Many.polar_symm q w,add_assoc]
  rw [mul_comm (Scalar.value q w),tensor_add_self,add_zero,
    mul_comm (C x),add_left_comm,tensor_add_self,add_zero]

theorem test_shift (ht : tensorIn t ⊤) (x w) :
    test t (x+w) w = test t x w + test t w w := by
  have hh : tensorPol t w w = 0 := by
    have hu := testPol_left t ht 0 0 w
    rw [zero_add] at hu
    have hz : tensorPol t 0 w = 0 := add_left_cancel (hu.symm.trans (add_zero _).symm)
    have h0 := testPol_split t 0 w
    rw [zero_add,hz,zero_add] at h0
    rw [tensorPol,twice,show t 0 = 0 from add_right_cancel (h0.symm.trans (zero_add _).symm),
      sub_sub,vector_add_self,sub_zero]
  rw [test_add_left t ht,three,hh,Prod.fst_zero,LinearMap.zero_apply,add_zero,tensor_add_self,add_zero]

theorem recover_zero (ht : tensorIn t ⊤) (hw : C w = 1)
    (hz : ∀ x, recover C t w x = 0) : ∀ x, test t x w = 0 ∧ test t w x = 0 := by
  have hh := hz w
  rw [recover,hw,one_mul,one_mul,tensor_add_self,add_zero] at hh
  have he (y) := hz y
  simp only [recover,hh,mul_zero,add_zero] at he
  intro x
  have hu := he (x+w)
  rw [test_shift ht,map_add,hw,test_add_right t ht,hh,add_zero,add_zero,add_mul,one_mul,
    ← add_assoc,he,zero_add] at hu
  exact ⟨by simpa only [hu,mul_zero,add_zero] using he x,hu⟩

theorem complete (ht : tensorIn t ⊤) (hw : C w = 1)
    (hz : ∀ x, recover C t w x = 0) (hp : partialLaw C t) : tensorLaw t := by
  have hf := recover_zero ht hw hz
  have he (x y) : test t (x+w) y = test t x y := by
    have hh := test_add_left t ht x y w
    rw [(hf _).1,(hf _).1,(hf _).1,zero_add,zero_add] at hh
    have h3 : three t x w y = three t x y w := by
      unfold three
      rw [testPol_comm t w y,add_left_comm]
    rw [test_add_left t ht,(hf _).2,add_zero,h3,← hh,add_zero]
  have hu (x y) (hy : C y = 0) : test t x y = 0 := by
    rcases scalar_cases (C x) with hx|hx
    · exact hp x y hx hy
    rw [← he x y]
    exact hp _ _ (by rw [map_add,hx,hw,tensor_add_self]) hy
  intro x y
  change test t x y = 0
  rcases scalar_cases (C y) with hy|hy
  · exact hu x y hy
  have hh := hu x (y+w) (by rw [map_add,hy,hw,tensor_add_self])
  rwa [test_add_right t ht,(hf _).1,add_zero] at hh

end Gruppen2048.Binary.Fourth.Flat.Joint
