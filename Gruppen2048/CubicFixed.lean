module

public import Gruppen2048.CubicMoves
public import Mathlib.Algebra.Group.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Fixpunkte affiner Abbildungen

Es sei `V` eine endliche abelsche Gruppe und `f g : V → V` mit
`f (x + y) = f x + g y`. Dann ist `f` affin mit linearem Anteil `g`.
Besitzt `f` einen Fixpunkt, so hat `f` genau so viele Fixpunkte wie `g`,
andernfalls gar keinen.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third

/-- Eine affine Abbildung ist ihr linearer Anteil, verschoben um den Wert bei `0`. -/
theorem affine_apply_eq {V : Type} [AddCommGroup V] (f g : V → V)
    (ha : ∀ x y, f (x + y) = f x + g y) (x : V) : f x = f 0 + g x := by
  have h := ha 0 x
  rwa [zero_add x] at h

/-- Ist `a` ein Fixpunkt von `f`, so ist `x` genau dann ein Fixpunkt von `f`,
wenn `x - a` ein Fixpunkt des linearen Anteils `g` ist. -/
theorem affine_fixed_iff {V : Type} [AddCommGroup V] (f g : V → V)
    (ha : ∀ x y, f (x + y) = f x + g y) (a : V) (h : f a = a) (x : V) :
    f x = x ↔ g (x - a) = x - a := by
  -- Zerlegung von `x` als `a + (x - a)`
  have hx : f x = a + g (x - a) := by
    have h1 := ha a (x - a)
    rwa [add_sub_cancel, h] at h1
  constructor
  · intro e
    have e' : a + g (x - a) = x := hx.symm.trans e
    calc
      g (x - a) = a + g (x - a) - a := (add_sub_cancel_left _ _).symm
      _ = x - a := congrArg (fun z => z - a) e'
  · intro e
    calc
      f x = a + g (x - a) := hx
      _ = a + (x - a) := congrArg (fun z => a + z) e
      _ = x := add_sub_cancel a x

/-- Hat `f` einen Fixpunkt `a`, so liefert die Verschiebung um `a` eine Bijektion
zwischen den Fixpunkten von `f` und denen von `g`. -/
theorem fixed_count_eq {V : Type} [AddCommGroup V] [Finite V] (f g : V → V)
    (ha : ∀ x y, f (x + y) = f x + g y) (a : V) (h : f a = a) :
    Nat.card {x : V // f x = x} = Nat.card {x : V // g x = x} := by
  let e : {x : V // f x = x} ≃ {x : V // g x = x} :=
    { toFun := fun x => ⟨x.1 - a, (affine_fixed_iff f g ha a h x.1).1 x.2⟩
      invFun := fun y => ⟨a + y.1, (affine_fixed_iff f g ha a h (a + y.1)).2 (by
        rw [add_sub_cancel_left]
        exact y.2)⟩
      left_inv := fun x => Subtype.ext (add_sub_cancel a x.1)
      right_inv := fun y => Subtype.ext (add_sub_cancel_left a y.1) }
  exact Nat.card_congr e

open Classical in
/-- Die Fixpunktzahl von `f` ist entweder die Fixpunktzahl von `g` oder null,
je nachdem, ob `f` überhaupt einen Fixpunkt besitzt. -/
theorem fixed_count_iff {V : Type} [AddCommGroup V] [Finite V] (f g : V → V)
    (ha : ∀ x y, f (x + y) = f x + g y) :
    Nat.card {x : V // f x = x} =
      if (∃ x, f x = x) then Nat.card {x : V // g x = x} else 0 := by
  by_cases h : ∃ x, f x = x
  · -- Fall 1: Es gibt einen Fixpunkt, also greift die Verschiebung.
    rw [ite_eq_left h]
    obtain ⟨a, hfa⟩ := h
    exact fixed_count_eq f g ha a hfa
  · -- Fall 2: Ohne Fixpunkt ist der Untertyp leer.
    rw [ite_eq_right h]
    have : IsEmpty {x : V // f x = x} := ⟨fun x => h ⟨x.1, x.2⟩⟩
    exact Nat.card_of_isEmpty

/-- `f` hat genau dann einen Fixpunkt, wenn `f 0` im Bild von `x ↦ x - g x` liegt. -/
theorem has_fixed_iff {V : Type} [AddCommGroup V] [Finite V] (f g : V → V)
    (ha : ∀ x y, f (x + y) = f x + g y) :
    (∃ x, f x = x) ↔ (∃ x, x - g x = f 0) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, sub_eq_iff_eq_add.2 (hx.symm.trans (affine_apply_eq f g ha x))⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, (affine_apply_eq f g ha x).trans (sub_eq_iff_eq_add.1 hx).symm⟩

end Gruppen2048.Binary.Third
