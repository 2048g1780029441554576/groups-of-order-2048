module

public import Gruppen2048.QuarticFlatPattern
public import Gruppen2048.CubicPlaneProduct
public import Gruppen2048.CubicLineMap
public import Gruppen2048.CubicRowSpace

/-! Scalar quadratic coefficients and divisibility by the distinguished character. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Scalar

open Third Third.Pairing

variable {d e : ℕ}

def form (q : Coeffs d) (x y : Vec d) : F := toField (bil q x y)

def value (q : Coeffs d) (x : Vec d) : F := toField (diag q x)

theorem left (q : Coeffs d) (x y z) : form q (x+y) z = form q x z + form q y z := by
  simp only [form,bil,Pi.add_apply,add_mul,add_smul,Finset.sum_add_distrib,map_add]

theorem right (q : Coeffs d) (x y z) : form q x (y+z) = form q x y + form q x z := by
  simp only [form,bil,Pi.add_apply,mul_add,add_smul,Finset.sum_add_distrib,map_add]

theorem normal (q : Coeffs d) : Normal (form q) := normal_bil (left q) (right q)

theorem represent {f : Vec d → Vec d → F} (h : Normal f) :
    ∃ q, ∀ x, f x x = value q x := by
  obtain ⟨q,hq⟩ := h.quad
  exact ⟨columns q.val,fun x => by rw [value,reconstruct _ q.property.1 q.property.2,hq]⟩

theorem ext {q r : Coeffs d} (he : ∀ x, value q x = value r x) : q = r :=
  diag_injective (funext fun x => toField_inj (he x))

theorem add (q r : Coeffs d) (x) : value (q+r) x = value q x + value r x := by
  rw [value,diag_add,map_add]; rfl

theorem sub (q r : Coeffs d) (x) : value (q-r) x = value q x - value r x := by
  rw [value,diag_sub,map_sub]; rfl

theorem scale (c : F) (q : Coeffs d) (x) : value (c • q) x = c * value q x := by
  rcases scalar_cases c with rfl|rfl
  · rw [zero_smul,value,diag_zero,map_zero,zero_mul]
  rw [one_smul,one_mul]

theorem pure (c l : Covec d) (x) : value (pureLinear c l) x = c x * l x := by
  rw [value,pureLinear_apply,diag_productCol,toField_from]

theorem vanish_iff (a : Base d e) (q : Coeffs d) :
    (∀ x, a.C x = 0 → value q x = 0) ↔ q ∈ LinearMap.range (pureLinear a.C) := by
  constructor
  · intro h
    obtain ⟨l,hl⟩ := a.divide (value q) (fun x y => form q x y + form q y x)
      ((normal q).diagonal) (fun x y z => by rw [left,right,add_add_add_comm]) h
    exact ⟨l,ext fun x => (pure a.C l x).trans (hl x).symm⟩
  rintro ⟨l,rfl⟩ x hx
  rw [pure,hx,zero_mul]

end Gruppen2048.Binary.Fourth.Flat.Scalar
