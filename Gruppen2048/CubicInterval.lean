module

public import Gruppen2048.CubicIntrinsicBurnside
public import Gruppen2048.CubicTensorSpace

/-! Invariante Unterräume zwischen zwei Schranken. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Interval

variable {V : Type} [AddCommGroup V] [Module F V]

def Stable (f : V →ₗ[F] V) (E : Submodule F V) : Prop :=
  ∀ x ∈ E, f x ∈ E

abbrev Between (f : V →ₗ[F] V) (I K : Submodule F V) (e : ℕ) :=
  {E : Submodule F V // I ≤ E ∧ E ≤ K ∧ Stable f E ∧ Module.finrank F E = e}

abbrev Planes (f : V →ₗ[F] V) (e : ℕ) :=
  {E : Submodule F V // Stable f E ∧ Module.finrank F E = e}

def inside (f : V →ₗ[F] V) (K : Submodule F V) (hk : Stable f K) : K →ₗ[F] K :=
  f.restrict (fun x hx => hk x hx)

end Gruppen2048.Binary.Third.Interval
