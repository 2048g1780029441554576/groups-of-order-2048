module

public import Gruppen2048.CubicDualTypes
public import Gruppen2048.CubicSupportNonzero
public import Gruppen2048.CubicSupportTransport
public import Gruppen2048.CubicMiddleAll
public import Gruppen2048.CubicMiddleMatch

/-! Die mittlere Basis entfällt, wenn die Abbildung aus der ersten
Schicht zusammen mit dem Zeilenraum festgehalten wird. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d e : ℕ}

abbrev Target (d : ℕ) := Covec d × F
abbrev TensorFn (d : ℕ) := Vec d → Target d
abbrev Coeffs (d : ℕ) := Pair d → Vec 1

def tensorFn (s : Family d e) (S : Vec e →ₗ[F] Vec 1) (B : ActionData d e 1) :
    TensorFn d := fun x => supportMap S B (quad s x)

def tensorSpan (t : TensorFn d) : Submodule F (Target d) :=
  Submodule.span F (Set.range t)

def tensorPol (t : TensorFn d) (x y : Vec d) : Target d :=
  t (x+y) - t x - t y

def tensorLaw (t : TensorFn d) : Prop :=
  ∀ x y, (tensorPol t x y).2 + ((tensorPol t x y).1 x + (t x).1 y) = 0

def tensorIn (t : TensorFn d) (E : Submodule F (Coeffs d)) : Prop :=
  ∀ U : Target d →ₗ[F] Vec 1, ∃ a ∈ E, ∀ x, diag a x = U (t x)

def tensorMove (P : Vec d ≃ₗ[F] Vec d) (t : TensorFn d) : TensorFn d :=
  fun x => pullPair P (t (P.symm x))

structure Intrinsic (d e : ℕ) where
  t : TensorFn d
  E : Submodule F (Coeffs d)
  y : Coval d
  dim : Module.finrank F E = e
  inside : tensorIn t E
  ok : tensorLaw t
  nz : tensorSpan t ≠ ⊥
  vanish : E ≤ LinearMap.ker y
  flag : supported (dualFormEquiv y) (tensorSpan t)

end Gruppen2048.Binary.Third
