module

public import Gruppen2048.CubicFormula

/-! Eliminieren des dualen Parameters durch Vertauschen der beiden
Kerne einer Paarung. Die Zwischenräume sind Unterräume von
Abbildungen aus einem kleinen Koordinatenraum in einen festen Zielraum. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

variable {V : Type} [AddCommGroup V] [Module F V] {k : ℕ}

def test (H : Submodule F (Vec k →ₗ[F] V)) (y : Module.Dual F V) :
    H →ₗ[F] Covec k where
  toFun X := y.comp X.val
  map_add' X Z := LinearMap.ext fun x => map_add y (X.val x) (Z.val x)
  map_smul' c X := LinearMap.ext fun x => map_smul y c (X.val x)

def evalAt (H : Submodule F (Vec k →ₗ[F] V)) (x : Vec k) : H →ₗ[F] V where
  toFun X := X.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def zeros (H : Submodule F (Vec k →ₗ[F] V)) (Y : Submodule F (Module.Dual F V))
    (x : Vec k) : Submodule F (Module.Dual F V) :=
  Y ⊓ (LinearMap.range (evalAt H x)).dualAnnihilator

end Gruppen2048.Binary.Third.Pairing
