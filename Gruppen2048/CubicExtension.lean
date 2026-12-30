module

public import Gruppen2048.CubicLift
public import Gruppen2048.CubicCriterion

/-! Der abelsche Kern und die Multiplikation einer dreistufigen Erweiterung.
Der abelsche Kern darf Elemente der Ordnung vier enthalten. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {M : Type} [AddCommGroup M] {d e h : ℕ}

abbrev ActionData (d e h : ℕ) := Vec d →ₗ[F] Vec e →ₗ[F] Vec h

structure Layers (M : Type) [AddCommGroup M] (e h : ℕ) where
  inc : Vec h →+ M
  proj : M →+ Vec e
  inj : Function.Injective inc
  surj : Function.Surjective proj
  exact : ∀ a, proj a = 0 ↔ ∃ z, inc z = a
  square : Vec e →ₗ[F] Vec h
  dbl : ∀ a, inc (square (proj a)) = a + a

def beta (s : Family d e) (S : Vec e →ₗ[F] Vec h) : Cubic d h :=
  fun x y z => ∑ p : Pair d,
    (x p.val.1 * y p.val.1 * z p.val.2 + x p.val.1 * y p.val.2 * z p.val.2) • S (coeff s p)

def cup (s : Family d e) (B : ActionData d e h) : Cubic d h :=
  fun x y z => B x (cross s y z)

def defect (s : Family d e) (S : Vec e →ₗ[F] Vec h) (B : ActionData d e h) : Cubic d h :=
  beta s S + cup s B

namespace Layers

variable (L : Layers M e h)

theorem proj_inc (z : Vec h) : L.proj (L.inc z) = 0 :=
  (L.exact _).mpr ⟨z,rfl⟩

theorem inc_twice (z : Vec h) : L.inc z + L.inc z = 0 := by
  rw [← map_add,twice,map_zero]

theorem neg_inc (z : Vec h) : -L.inc z = L.inc z :=
  neg_eq_of_add_eq_zero_left (L.inc_twice z)

include L in
theorem fourth (a : M) : a+a+(a+a) = 0 := by
  rw [← L.dbl a,L.inc_twice]

def Above (s : Family d e) (v : Pair d → M) : Prop :=
  ∀ p, L.proj (v p) = coeff s p

theorem above_exists (s : Family d e) : ∃ v, L.Above s v :=
  Classical.axiomOfChoice (fun p => L.surj (coeff s p))

def factor (v : Pair d → M) (c : Cochain d h) (x y : Vec d) : M :=
  sectionLift v x y + L.inc (c x y)

def extension (B : ActionData d e h) (t : Vec d → Vec d → M)
    (a b : Vec d × M) : Vec d × M :=
  (a.1+b.1, a.2+b.2+L.inc (B a.1 (L.proj b.2))+t a.1 b.1)

def Cocycle (B : ActionData d e h) (t : Vec d → Vec d → M) : Prop :=
  ∀ x y z, t x y + t (x+y) z - t x (y+z) - t y z = L.inc (B x (L.proj (t y z)))

end Layers

end Gruppen2048.Binary.Third
