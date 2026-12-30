module

public import Gruppen2048.CubicTensorSum
public import Gruppen2048.CubicLineKernel
public import Gruppen2048.CubicOne

/-! Die Tensoren mit eindimensionalem Träger. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d : ℕ}

def lineForm (l b : Covec d) : Coeffs d :=
  productCol b b + productCol l b

def lineTensor (l b : Covec d) : TensorFn d :=
  fun x => (b x + l x * b x) • ((l,1) : Target d)

theorem lineForm_diag (l b : Covec d) (x : Vec d) :
    diag (lineForm l b) x = fromField (b x + l x * b x) := by
  rw [lineForm,diag_add,diag_productCol,diag_productCol,← map_add]
  rcases scalar_cases (b x) with hx | hx <;> simp [hx]

theorem lineTensor_snd (l b : Covec d) (x : Vec d) :
    (lineTensor l b x).2 = b x + l x * b x := mul_one _

theorem lineTensor_fst (l b : Covec d) (x : Vec d) :
    (lineTensor l b x).1 = (b x + l x * b x) • l := rfl

end Gruppen2048.Binary.Third
