module

public import Gruppen2048.PcSpaceAxis

/-!
# Einheitsvektoren unter den drei Achsenprojektionen

Zu jeder der drei Geraden in der Ebene der ersten beiden Koordinaten gehört
eine Pivotstelle. Der zugehörige Einheitsvektor wird von der Projektion auf
den ersten Einheitsvektor abgebildet. Alle Einheitsvektoren ab der Stelle 2
rücken dagegen nur um eine Stelle nach vorn. Entsprechend verschiebt die
Projektion entlang der ganzen Ebene die Bitdarstellung um zwei Stellen.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

/-- Ein Einheitsvektor hat an seiner eigenen Stelle den Wert 1. -/
theorem unit_value_self {d : ℕ} (i : Fin d) : (unit i : Vec d) i = 1 := by
  change (if i = i then (1 : F) else 0) = 1
  exact if_pos rfl

/-- Ein Einheitsvektor verschwindet an jeder anderen Stelle. -/
theorem unit_value_ne {d : ℕ} {i j : Fin d} (h : i ≠ j) : (unit i : Vec d) j = 0 := by
  change (if i = j then (1 : F) else 0) = 0
  exact if_neg h

/-- Das gemeinsame Verschieben von Index und Stelle ändert den Wert nicht. -/
theorem unit_value_succ {d : ℕ} (i j : Fin d) :
    (unit i.succ : Vec (d+1)) j.succ = (unit i : Vec d) j := by
  by_cases h : i = j
  · subst h
    exact (unit_value_self i.succ).trans (unit_value_self i).symm
  · have hs : i.succ ≠ j.succ := fun he => h (Fin.succ_injective _ he)
    exact (unit_value_ne hs).trans (unit_value_ne h).symm

/-- Die Pivotstelle einer Achse: Ihr Einheitsvektor liegt nicht auf der Achse
und wird auf den ersten Einheitsvektor des Quotienten abgebildet. -/
def Axis.pivot (s : Axis) (e : ℕ) : Fin (e+2) :=
  match s with
  | .second => 0
  | _ => Fin.succ 0

/-- Der Einheitsvektor der Pivotstelle geht auf den ersten Einheitsvektor. -/
theorem Axis.project_pivot (s : Axis) (e : ℕ) :
    s.project e (unit (s.pivot e)) = unit 0 := by
  funext j
  cases j using Fin.cases with
  | zero =>
    rw [Axis.project_zero]
    have hr : (unit 0 : Vec (e+1)) 0 = 1 := unit_value_self 0
    have h1 : (unit (Fin.succ 0) : Vec (e+2)) (Fin.succ 0) = 1 :=
      unit_value_self (Fin.succ 0)
    cases s with
    | first =>
      change (unit (Fin.succ 0) : Vec (e+2)) (Fin.succ 0) = (unit 0 : Vec (e+1)) 0
      exact h1.trans hr.symm
    | second =>
      change (unit 0 : Vec (e+2)) 0 = (unit 0 : Vec (e+1)) 0
      exact (unit_value_self 0).trans hr.symm
    | both =>
      -- Hier trägt nur der zweite Summand bei.
      have h0 : (unit (Fin.succ 0) : Vec (e+2)) 0 = 0 :=
        unit_value_ne (Fin.succ_ne_zero 0)
      change (unit (Fin.succ 0) : Vec (e+2)) 0 +
        (unit (Fin.succ 0) : Vec (e+2)) (Fin.succ 0) = (unit 0 : Vec (e+1)) 0
      rw [h0, h1, hr, zero_add]
  | succ i =>
    rw [Axis.project_succ]
    have hr : (unit 0 : Vec (e+1)) i.succ = 0 :=
      unit_value_ne (Fin.succ_ne_zero i).symm
    -- Die Pivotstelle ist 0 oder 1 und trifft daher keine Stelle ab 2.
    have hp : s.pivot e ≠ i.succ.succ := by
      cases s with
      | first =>
        change (0 : Fin (e+1)).succ ≠ i.succ.succ
        exact fun he => Fin.succ_ne_zero i (Fin.succ_injective _ he.symm)
      | second =>
        change (0 : Fin (e+2)) ≠ i.succ.succ
        exact (Fin.succ_ne_zero _).symm
      | both =>
        change (0 : Fin (e+1)).succ ≠ i.succ.succ
        exact fun he => Fin.succ_ne_zero i (Fin.succ_injective _ he.symm)
    exact (unit_value_ne hp).trans hr.symm

/-- Die Einheitsvektoren ab der Stelle 2 rücken unter jeder der drei
Projektionen um genau eine Stelle nach vorn. -/
theorem Axis.project_rest {e : ℕ} (s : Axis) (i : Fin e) :
    s.project e (unit i.succ.succ) = unit i.succ := by
  funext j
  cases j using Fin.cases with
  | zero =>
    rw [Axis.project_zero]
    have h0 : (unit i.succ.succ : Vec (e+2)) 0 = 0 :=
      unit_value_ne (Fin.succ_ne_zero _)
    have h1 : (unit i.succ.succ : Vec (e+2)) (Fin.succ 0) = 0 :=
      unit_value_ne (fun he => Fin.succ_ne_zero i (Fin.succ_injective _ he))
    have hr : (unit i.succ : Vec (e+1)) 0 = 0 :=
      unit_value_ne (Fin.succ_ne_zero i)
    change s.reduce ((unit i.succ.succ : Vec (e+2)) 0)
      ((unit i.succ.succ : Vec (e+2)) (Fin.succ 0)) = (unit i.succ : Vec (e+1)) 0
    rw [h0, h1, hr]
    cases s with
    | first => rfl
    | second => rfl
    | both => exact add_zero (0 : F)
  | succ j =>
    rw [Axis.project_succ]
    exact unit_value_succ i.succ j.succ

/-- Die Projektion entlang der ganzen Ebene verschiebt die Einheitsvektoren
ab der Stelle 2 um zwei Stellen nach vorn. -/
theorem dropTwo_unit {e : ℕ} (i : Fin e) : dropTwo e (unit i.succ.succ) = unit i := by
  funext j
  change (unit i.succ.succ : Vec (e+2)) j.succ.succ = (unit i : Vec e) j
  exact (unit_value_succ i.succ j.succ).trans (unit_value_succ i j)

/-- In der Bitdarstellung ist die Projektion entlang der ganzen Ebene eine
Verschiebung um zwei Stellen nach rechts. -/
theorem dropTwo_unpack (e x : ℕ) :
    dropTwo e (unpack (e+2) x) = unpack e (x >>> 2) := by
  have h1 : dropFirst (e+1) (unpack (e+2) x) = unpack (e+1) (x >>> 1) :=
    dropFirst_unpack (e+1) x
  have h2 : dropFirst e (dropFirst (e+1) (unpack (e+2) x)) =
      dropFirst e (unpack (e+1) (x >>> 1)) := by
    rw [h1]
  have h3 : dropFirst e (unpack (e+1) (x >>> 1)) = unpack e ((x >>> 1) >>> 1) :=
    dropFirst_unpack e (x >>> 1)
  -- Zwei einfache Verschiebungen ergeben eine doppelte.
  have h4 : (x >>> 1) >>> 1 = x >>> 2 := (Nat.shiftRight_add x 1 1).symm
  change dropFirst e (dropFirst (e+1) (unpack (e+2) x)) = unpack e (x >>> 2)
  exact (h2.trans h3).trans (congrArg (fun y => unpack e y) h4)

end Gruppen2048.Binary.Space
