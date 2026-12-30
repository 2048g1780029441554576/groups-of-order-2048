module

public import Gruppen2048.CubicLineBits
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Anzahl aller Unterräume fester Dimension

Für die Identität ist jeder Unterraum invariant. Injektive lineare Abbildungen
`Vec k → V` entsprechen über die Bilder der Einheitsvektoren genau den linear
unabhängigen `k`-Tupeln in `V`. Daraus folgt die Anzahl der `k`-dimensionalen
Unterräume als Quotient zweier Rahmenzahlen.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Interval

variable {V : Type} [AddCommGroup V] [Module F V]

/-- Jeder Unterraum ist unter der Identität invariant. -/
theorem stable_id (E : Submodule F V) :
    Stable (LinearMap.id : V →ₗ[F] V) E :=
  fun _ hx => hx

/-- Ein endlichdimensionaler Raum über dem Zweierkörper ist endlich. -/
theorem space_finite [Module.Finite F V] : Finite V := by
  have h : Module.finrank F V =
      Module.finrank F (Vec (Module.finrank F V)) :=
    (finrank_vec_frames (Module.finrank F V)).symm
  let e : V ≃ₗ[F] Vec (Module.finrank F V) := LinearEquiv.ofFinrankEq _ _ h
  exact Finite.of_injective (fun x : V => e x) e.injective

/-! ### Einheitsspalten -/

/-- Der Einheitsvektor `unit i` in der Schreibweise mit `Pi.single`. -/
theorem unit_single_id {k : ℕ} (i : Fin k) :
    (unit i : Vec k) = (Pi.single i 1 : Fin k → F) := by
  funext j
  by_cases h : j = i
  · subst h
    simp [unit]
  · simp [unit, h, Ne.symm h]

/-- Die Spalten einer linearen Abbildung, also die Bilder der Einheitsvektoren. -/
def unitColumns {k : ℕ} (X : Vec k →ₗ[F] V) : Fin k → V :=
  fun i => X (unit i)

/-- Eine lineare Abbildung wird aus ihren Spalten zurückgewonnen. -/
theorem lift_unitColumns {k : ℕ} (X : Vec k →ₗ[F] V) :
    Pairing.liftCombine (unitColumns X) = X := by
  apply Pairing.lift_hom_ext
  intro i
  exact (Pairing.liftCombine_single (unitColumns X) i).trans
    (congrArg X (unit_single_id i))

/-- Die Spalten der aus `v` gebildeten Abbildung sind wieder `v`. -/
theorem unitColumns_lift {k : ℕ} (v : Fin k → V) :
    unitColumns (Pairing.liftCombine v) = v := by
  funext i
  exact (congrArg (Pairing.liftCombine v) (unit_single_id i)).trans
    (Pairing.liftCombine_single v i)

/-- Eine Familie ist genau dann linear unabhängig, wenn die zugehörige
lineare Abbildung injektiv ist. -/
theorem independent_iff_lift_injective {k : ℕ} (v : Fin k → V) :
    LinearIndependent F v ↔ Function.Injective (Pairing.liftCombine v) := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h x y hxy
    have h0 : Pairing.liftCombine v (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    have h1 := h (x - y) h0
    funext i
    have h2 : x i - y i = 0 := h1 i
    exact sub_eq_zero.mp h2
  · intro h g hg i
    have h0 : Pairing.liftCombine v g = Pairing.liftCombine v (0 : Vec k) := by
      rw [map_zero]
      exact hg
    exact congrFun (h h0) i

/-! ### Injektive Abbildungen und unabhängige Familien -/

/-- Injektive Abbildungen `Vec k → V` entsprechen den linear unabhängigen
`k`-Tupeln in `V`. -/
noncomputable def basedIdEquiv (k : ℕ) :
    Based (LinearMap.id : V →ₗ[F] V) k ≃
      {s : Fin k → V // LinearIndependent F s} where
  toFun X := ⟨unitColumns X.val,
    (independent_iff_lift_injective (unitColumns X.val)).mpr (by
      rw [lift_unitColumns]
      exact X.property.1)⟩
  invFun s := ⟨Pairing.liftCombine s.val,
    (independent_iff_lift_injective s.val).mp s.property,
    stable_id _⟩
  left_inv X := Subtype.ext (lift_unitColumns X.val)
  right_inv s := Subtype.ext (unitColumns_lift s.val)

/-- Anzahl der injektiven linearen Abbildungen `Vec k → V`. -/
theorem based_id_card [Module.Finite F V] (k : ℕ)
    (hk : k ≤ Module.finrank F V) :
    Nat.card (Based (LinearMap.id : V →ₗ[F] V) k) =
      frames (Module.finrank F V) k := by
  have : Finite V := space_finite
  let : Fintype V := Fintype.ofFinite V
  refine (Nat.card_congr (basedIdEquiv (V := V) k)).trans
    ((card_linearIndependent hk).trans ?_)
  rw [show Fintype.card F = 2 from ZMod.card 2]
  exact Fin.prod_univ_eq_prod_range
    (fun i => (2 ^ Module.finrank F V - 2 ^ i : ℕ)) k

/-! ### Anzahl der Unterräume -/

/-- Die Anzahl der `k`-dimensionalen Unterräume von `V` ist der Quotient aus der
Anzahl unabhängiger `k`-Tupel in `V` und der Ordnung von `First k`. -/
theorem planes_id [Module.Finite F V] (k : ℕ)
    (hk : k ≤ Module.finrank F V) :
    Nat.card (Planes (LinearMap.id : V →ₗ[F] V) k) =
      frames (Module.finrank F V) k / frames k k := by
  rw [planes_card_eq_div, based_id_card k hk,
    show Nat.card (First k) = frames k k from basis_count k]

end Gruppen2048.Binary.Third.Interval
