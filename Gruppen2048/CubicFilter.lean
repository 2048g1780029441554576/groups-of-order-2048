module

public import Gruppen2048.CubicLineSum

/-! Lösungsräume vor und nach dem Übergang zum Quotienten. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

variable {V : Type} [AddCommGroup V] [Module F V] {k : ℕ}

def filtered (H : Submodule F (Vec k →ₗ[F] V)) (N : Submodule F V) (x : Vec k) :
    Submodule F (Vec k →ₗ[F] V) :=
  H ⊓ N.comap (LinearMap.applyₗ (R := F) (M₂ := V) x)

def post (I : Submodule F V) (k : ℕ) :
    (Vec k →ₗ[F] V) →ₗ[F] (Vec k →ₗ[F] V ⧸ I) where
  toFun X := I.mkQ.comp X
  map_add' X Z := LinearMap.ext fun x => map_add I.mkQ (X x) (Z x)
  map_smul' c X := LinearMap.ext fun x => map_smul I.mkQ c (X x)

def component (I : Submodule F V) (k : ℕ) : Submodule F (Vec k →ₗ[F] V) :=
  LinearMap.ker (post I k)

end Gruppen2048.Binary.Third.Pairing
