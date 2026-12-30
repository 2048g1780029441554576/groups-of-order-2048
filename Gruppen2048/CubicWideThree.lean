module

public import Gruppen2048.CubicWideSharedRows
public import Gruppen2048.CubicWideClasses

/-! The universal three-dimensional solution for a two-dimensional
middle layer with a common first factor. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Three

open Pairing

variable {d : ℕ} {s : Family d 2}

def square : Vec 2 →ₗ[F] Vec 3 := matrixUnit 0 0 + matrixUnit 1 1

def product : ActionData 2 2 3 :=
  (coordForm 0).smulRight (matrixUnit 0 0 + matrixUnit 1 2) +
  (coordForm 1).smulRight (matrixUnit 1 1 + matrixUnit 0 2)

theorem product_apply (v w : Vec 2) :
    product v w = (v 0 * w 0) • unit 0 + (v 1 * w 1) • unit 1 +
      (v 0 * w 1 + v 1 * w 0) • unit 2 := by
  change v 0 • (w 0 • unit 0 + w 1 • unit 2) + v 1 • (w 1 • unit 1 + w 0 • unit 2) = _
  rw [smul_add,smul_add,add_smul,add_add_add_comm,smul_smul,smul_smul,smul_smul,smul_smul]

theorem product_comm (v w : Vec 2) : product v w = product w v := by
  rw [product_apply,product_apply,mul_comm (v 0),mul_comm (v 1),mul_comm (v 0),mul_comm (v 1),
    add_comm (w 1 * v 0)]

theorem product_self (v : Vec 2) : product v v = square v := by
  rw [product_apply,carrier_scalar_idem,carrier_scalar_idem,mul_comm (v 1) (v 0),
    show v 0 * v 1 + v 0 * v 1 = 0 from deltaWords_add_self _,zero_smul,add_zero]
  rfl

variable (R : Shared s)

def action : ActionData d 2 3 := product.comp R.w + R.l.smulRight square

theorem action_apply (x : Vec d) (v : Vec 2) :
    action R x v = product (R.w x) v + R.l x • square v := rfl

theorem compatible : Compatible s square (action R) := by
  intro x y
  rw [R.eq,R.eq,R.quad_eq,action_apply,action_apply]
  have h1 (a b : Vec 3) : a + (b + a + b) = 0 := by
    rw [add_right_comm b,twice,zero_add,twice]
  have h2 (a b c : Vec 3) : (a + c) + (b + c + (a + c) + (b + c)) = 0 := by
    rw [add_right_comm (b+c),twice,zero_add,twice]
  rcases scalar_cases (R.l x) with hx | hx <;>
    rcases scalar_cases (R.l y) with hy | hy <;>
      simp only [hx,hy,zero_smul,one_smul,add_zero,zero_add,map_zero,map_add,
        product_self,product_comm (R.w y) (R.w x)]
  · exact twice _
  · exact h1 _ _
  · exact h2 _ _ _

theorem full : Full square (action R) := by
  rw [full_iff_solve,injective_iff_map_eq_zero]
  intro f hz
  have hs (v : Vec 2) : f (square v) = 0 :=
    congrFun (LinearMap.congr_fun (congrArg Prod.fst hz) v) 0
  have hb (x : Vec d) (v : Vec 2) : f (action R x v) = 0 :=
    congrFun (LinearMap.congr_fun (LinearMap.congr_fun (congrArg Prod.snd hz) x) v) 0
  have hc (v w : Vec 2) : f (product v w) = 0 := by
    obtain ⟨x,rfl⟩ := R.onto v
    have hh := hb x w
    rwa [action_apply,map_add,map_smul,hs,smul_zero,add_zero] at hh
  have hf (i : Fin 3) : f (unit i) = 0 := by
    fin_cases i
    · simpa [square,matrixUnit,coordForm,unit] using hs (unit 0)
    · simpa [square,matrixUnit,coordForm,unit] using hs (unit 1)
    · simpa [product_apply,unit] using hc (unit 0) (unit 1)
  apply LinearMap.ext
  intro v
  rw [← vec_units v,map_sum]
  simp only [hf,map_smul,smul_zero,Finset.sum_const_zero,LinearMap.zero_apply]

def solution : SolvePairs s 3 := ⟨(square,action R),compatible R,full R⟩

noncomputable def model : Datum d 2 3 := ofPair (solution R)

theorem score_eq_model (hd : Module.finrank F (solveSpace s) = 3) (P : First d)
    (U : Planes s 3) : score (datum U) P = score (model R) P := by
  apply score_pair U (solution R) _ P
  have ht (T : Planes s 3) : T.val = ⊤ := by
    let : AddCommGroup (solveSpace s) :=
      @Submodule.addCommGroup F (Scalars d 2) _ Prod.instAddCommGroup _ (solveSpace s)
    apply Submodule.eq_of_le_of_finrank_le (S₁ := T.val) le_top
    rw [finrank_top,hd,T.property]
  exact (ht ⟨_,solveRange_finrank (solution R)⟩).trans (ht U).symm

theorem score_unique (hd : Module.finrank F (solveSpace s) = 3) (P : parent s) :
    parentScore 3 P = score (model R) P.val := by
  classical
  let := Fintype.ofFinite (Planes s 3)
  let U : Planes s 3 := ⟨solveRange (solution R),solveRange_finrank _⟩
  have hu (T : Planes s 3) : T.val = ⊤ := by
    let : AddCommGroup (solveSpace s) :=
      @Submodule.addCommGroup F (Scalars d 2) _ Prod.instAddCommGroup _ (solveSpace s)
    apply Submodule.eq_of_le_of_finrank_le (S₁ := T.val) le_top
    rw [finrank_top,hd,T.property]
  unfold parentScore
  rw [Finset.sum_eq_single U]
  · exact score_eq_model R hd _ _
  · intro V _ hn
    exact (hn (Subtype.ext ((hu V).trans (hu U).symm))).elim
  · simp

#print axioms score_unique

end Gruppen2048.Binary.Third.Wide.Three
