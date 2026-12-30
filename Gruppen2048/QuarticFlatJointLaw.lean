module

public import Gruppen2048.QuarticFlatManyWeight
public import Gruppen2048.QuarticFlatJointWord
public import Gruppen2048.CubicFoldForms

/-! The contribution of one quadratic row to the cubic test. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold

variable {d : ℕ} {C : Covec d} {t : TensorFn d} {w : Vec d}

def fixedCol (u : Third.Target d) : Coeffs d →ₗ[F] ArrayQ d where
  toFun q p := toField (q p) • u
  map_add' q r := by funext p; simp [add_smul]
  map_smul' c q := by funext p; simp [smul_smul]

theorem fixedCol_value (u : Third.Target d) (q : Coeffs d) (x) :
    expand (fixedCol u q) x = Scalar.value q x • u := by
  change (∑ p : Pair d, (x p.val.1 * x p.val.2) • (toField (q p) • u)) = _
  simp only [Scalar.value,diag,bil,map_sum,map_smul,Finset.sum_smul,smul_smul,smul_eq_mul]

theorem fixedCol_polar (u : Third.Target d) (q : Coeffs d) (x y) :
    tensorPol (expand (fixedCol u q)) x y = Base.Many.polar q x y • u := by
  rw [tensorPol,fixedCol_value,fixedCol_value,fixedCol_value,Base.Many.diag_add,add_smul,add_smul]
  abel

theorem test_add (t u : TensorFn d) (x y) :
    test (t+u) x y = test t x y + test u x y := by
  have he : tensorPol (t+u) x y = tensorPol t x y + tensorPol u x y := by
    simp only [tensorPol,Pi.add_apply]; abel
  simp only [test,he,Pi.add_apply,target_add_snd,target_add_apply]
  abel

def extra (C : Covec d) (q : Coeffs d) := expand (fixedCol (C,0) q)

theorem test_extra (C : Covec d) (q : Coeffs d) (x y) :
    test (extra C q) x y = Base.Many.polar q x y * C x + Scalar.value q x * C y := by
  rw [extra,test,fixedCol_polar,fixedCol_value]
  simp [smul_eq_mul]

def partialLaw (C : Covec d) (t : TensorFn d) :=
  ∀ x y, C x = 0 → C y = 0 → test t x y = 0

def recover (C : Covec d) (t : TensorFn d) (w x : Vec d) :=
  test t x w + C x * (test t w x + C x * test t w w)

theorem recover_row (C : Covec d) (ht : tensorIn t ⊤) (w : Vec d) :
    ∃ q, ∀ x, Scalar.value q x = recover C t w x := by
  obtain ⟨a,_,ha⟩ := ht (fromField.comp (rowEvalForm w))
  let f (x y) := Scalar.form a x y +
    ((tensorPol t x w).2 * (tensorPol t y w).2 + (tensorPol t x w).1 y) +
    C x * (test t w y + C y * test t w w)
  have hf : Normal f := by
    apply normal_bil
    · intro x y z
      simp only [f,Scalar.left,testPol_left t ht,target_add_snd,target_add_apply,map_add,add_mul]
      abel
    intro x y z
    simp only [f,Scalar.right,testPol_left t ht,target_add_snd,test_add_right t ht,map_add,add_mul,mul_add]
    abel
  obtain ⟨q,hq⟩ := Scalar.represent hf
  have hh (x) : Scalar.form a x x = (t x).1 w :=
    (congrArg toField (ha x)).trans (toField_from _)
  refine ⟨q,fun x => ?_⟩
  rw [← hq]
  dsimp only [f,recover]
  rw [hh,Base.Single.scalar_square]
  unfold test
  abel

end Gruppen2048.Binary.Fourth.Flat.Joint
