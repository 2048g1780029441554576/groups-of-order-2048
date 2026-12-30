module

public import Gruppen2048.CubicAction
public import Gruppen2048.CubicBaseTypes
public import Gruppen2048.CubicFiberSum

/-! Die gesuchte Anzahl ist eine Summe von Bahnzahlen. Jeder Summand
wird über die Fixpunkte des Stabilisators bestimmt. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

open Layers Layers.Model

variable {d e h : ℕ}

namespace Datum

theorem fiber_card (A : Datum d e h) :
    Nat.card {t : Label.Types d e h // project t = A.baseClass} = Nat.card A.Orbits := by
  let W := {t : Label.Types d e h // project t = A.baseClass}
  let j : (Pair d → Vec h) → W := fun a => ⟨Quotient.mk _ (A,a),rfl⟩
  have hj : Function.Surjective j := by
    rintro ⟨t,ht⟩
    obtain ⟨a,ha⟩ := choose_in_class A t ht
    exact ⟨a,Subtype.ext ha⟩
  have key (a b : Pair d → Vec h) : j a = j b ↔ A.orbit a = A.orbit b := by
    rw [orbit_eq,Subtype.ext_iff]
    exact Quotient.eq
  choose r hr using A.orbit_onto
  let f : A.Orbits → W := fun x => j (r x)
  have hi : Function.Injective f := by
    intro x y he
    have hh := (key (r x) (r y)).mp he
    rwa [hr,hr] at hh
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨a,rfl⟩ := hj x
    exact ⟨A.orbit a,(key _ _).mpr (hr _)⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).symm

noncomputable def mass (A : Datum d e h) : ℕ :=
  let := Fintype.ofFinite A.stabilizer
  ∑ g : A.stabilizer, Nat.card (MulAction.fixedBy A.space g)

theorem burnside (A : Datum d e h) :
    A.mass = Nat.card A.Orbits * Nat.card A.stabilizer := by
  classical
  let := Fintype.ofFinite A.stabilizer
  let := Fintype.ofFinite A.space
  let := Fintype.ofFinite A.Orbits
  unfold mass
  simp only [Nat.card_eq_fintype_card]
  exact MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group A.stabilizer A.space

theorem orbit_card (A : Datum d e h) :
    Nat.card A.Orbits = A.mass / Nat.card A.stabilizer := by
  rw [A.burnside,Nat.mul_div_cancel _ (Nat.card_pos (α := A.stabilizer))]

theorem total {I : Type} [Fintype I] (r : I → Datum d e h)
    (hr : Function.Bijective (fun i => (r i).baseClass)) :
    Nat.card (Label.Types d e h) = ∑ i, (r i).mass / Nat.card (r i).stabilizer := by
  exact card_total_reps project (fun i => (r i).baseClass) hr _
    (fun i => (r i).fiber_card.trans (r i).orbit_card)

theorem profile_sum (hs : d+e+h = 11) (hd : 0 < d) (he : 0 < e) (hh : 0 < h)
    {I : Type} [Fintype I] (r : I → Datum d e h)
    (hr : Function.Bijective (fun i => (r i).baseClass)) :
    profileCount [d,e,h] = ∑ i, (r i).mass / Nat.card (r i).stabilizer :=
  (profile_three hs hd he hh).trans (total r hr)

/-- Eine Version ohne Annahme über ausgewählte Vertreter. -/
noncomputable def orbitSum (d e h : ℕ) : ℕ :=
  let := Fintype.ofFinite (BaseTypes d e h)
  ∑ i : BaseTypes d e h, i.out.mass / Nat.card i.out.stabilizer

theorem profile_orbit_sum (hs : d+e+h = 11) (hd : 0 < d) (he : 0 < e) (hh : 0 < h) :
    profileCount [d,e,h] = orbitSum d e h := by
  let := Fintype.ofFinite (BaseTypes d e h)
  apply profile_sum hs hd he hh (fun i : BaseTypes d e h => i.out)
  have hx : (fun i : BaseTypes d e h => i.out.baseClass) = id := funext Quotient.out_eq
  rw [hx]
  exact Function.bijective_id

end Datum

end Gruppen2048.Binary.Third
