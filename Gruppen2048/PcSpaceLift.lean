module

public import Gruppen2048.PcSpaceFreeConj
public import Gruppen2048.PcSpaceFreeRange
public import Gruppen2048.PcSpaceFreeFixed
public import Gruppen2048.PcSpaceAverage

/-! Schnitte der Projektion auf die letzte Schicht. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {d k : ℕ}

abbrev FixedLift (π : Vec d →ₗ[F] Vec k) (g : BasisChange d) (b : BasisChange k) :=
  {f : Columns d k // (∀ x, π (f x) = x) ∧ f ∈ (difference g b).ker}

abbrev VaryingLift (π : Vec d →ₗ[F] Vec k) (g : BasisChange d) :=
  Σ b : BasisChange k, {f : Columns d k // Avoids π.ker f ∧ f ∈ (difference g b).ker}

noncomputable def liftTerm (π : Vec d →ₗ[F] Vec k) (g : BasisChange d) (b : BasisChange k) :=
  Nat.card (FixedLift π g b)

theorem eq_on_lift {π : Vec d →ₗ[F] Vec k} {g : BasisChange d} {b : BasisChange k}
    (f : FixedLift π g b) (x : Vec k) : g (f.val x) = f.val (b x) :=
  (mem_difference_ker g b f.val).mp f.property.2 x

end Gruppen2048.Binary.Space
