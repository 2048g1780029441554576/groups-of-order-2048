module

public import Gruppen2048.QuarticFlatJointRecover

/-! A restricted cubic law extends uniquely with a row supported on the character. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold

variable {d : ℕ} {C : Covec d} {t : TensorFn d} {w : Vec d}

theorem full_iff (hw : C w = 1) (ht : tensorIn t ⊤) (q : Coeffs d) :
    tensorLaw (t + extra C q) ↔ partialLaw C t ∧
      ∀ x, Scalar.value q x = recover C t w x := by
  have he : partialLaw C (t + extra C q) ↔ partialLaw C t := by
    refine forall_congr' fun x => forall_congr' fun y =>
      forall_congr' fun hx => forall_congr' fun hy => ?_
    rw [test_add,test_extra,hx,hy,mul_zero,mul_zero,zero_add,add_zero]
  constructor
  · intro h
    have hu : ∀ x y, test (t + extra C q) x y = 0 := h
    refine ⟨he.mp (fun x y _ _ => hu x y),fun x => ?_⟩
    have hh : recover C (t + extra C q) w x = 0 := by simp [recover,hu]
    rw [recover_add,recover_extra hw] at hh
    exact add_left_cancel (hh.trans (tensor_add_self _).symm)
  rintro ⟨hp,hq⟩
  apply complete (family_in_add ht (expand_inside _)) hw _ (he.mpr hp)
  intro x
  change recover C (t + extra C q) w x = 0
  rw [recover_add,recover_extra hw,hq,tensor_add_self]

theorem unique_row (hc : C ≠ 0) (a : ArrayQ d) :
    partialLaw C (expand a) ↔ ∃! q : Coeffs d, lawMap d (a + fixedCol (C,0) q) = 0 := by
  obtain ⟨w,hw⟩ := exists_dual_eq_one C hc
  have he (q : Coeffs d) :
      lawMap d (a + fixedCol (C,0) q) = 0 ↔
      partialLaw C (expand a) ∧ ∀ x, Scalar.value q x = recover C (expand a) w x := by
    rw [lawMap_eq_zero,← law_system]
    change tensorLaw (expansion d (a + fixedCol (C,0) q)) ↔ _
    rw [map_add]
    exact full_iff hw (expand_inside a) q
  constructor
  · intro h
    obtain ⟨q,hq⟩ := recover_row C (expand_inside a) w
    exact ⟨q,(he _).mpr ⟨h,hq⟩,fun r hr =>
      Scalar.ext (fun x => ((he _).mp hr).2 x |>.trans (hq x).symm)⟩
  rintro ⟨q,hq,_⟩
  exact ((he _).mp hq).1

theorem law_fits {e : ℕ} (a : Base d e) (s : Covec e) (n : Vec d →ₗ[F] Covec e)
    (hn : ∀ x y, a.C x = 0 → a.C y = 0 → (t x).1 y = n y (quad a.S x))
    (hs : ∀ x, a.C x = 0 → (t x).2 = s (quad a.S x)) :
    partialLaw a.C t ↔ Base.Many.Fits a s n := by
  refine forall_congr' fun x => forall_congr' fun y =>
    forall_congr' fun hx => forall_congr' fun hy => ?_
  have hxy : a.C (x+y) = 0 := by rw [map_add,hx,hy,zero_add]
  have h1 : (tensorPol t x y).1 x = n x (cross a.S x y + cross a.S y x) := by
    simp only [tensorPol,Prod.fst_sub,LinearMap.sub_apply,hn _ _ hxy hx,hn _ _ hx hx,hn _ _ hy hx,
      motion_quad_add,map_add]
    abel
  have h2 : (tensorPol t x y).2 = s (cross a.S x y + cross a.S y x) := by
    simp only [tensorPol,Prod.snd_sub,hs _ hxy,hs _ hx,hs _ hy,motion_quad_add,map_add]
    abel
  dsimp only [test]
  rw [h1,h2,hn _ _ hx hy,← add_assoc,add_comm (s _),← Pairing.deltaWords_sub_eq_add,sub_eq_zero,eq_comm]

set_option Elab.async false in
#print axioms unique_row

end Gruppen2048.Binary.Fourth.Flat.Joint
