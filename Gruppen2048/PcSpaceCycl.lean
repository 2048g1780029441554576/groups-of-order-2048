module

public import Gruppen2048.PcSpaceSmall

/-!
# Zyklische Gleichungssysteme auf Tripeln

Ein System `g x = y`, `g y = z`, `g z = r x y z` ist durch `x` bereits
vollständig bestimmt. Die Zahl seiner Lösungen ist daher die Größe des Kerns
eines kubischen Polynoms in `g`.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {d : ℕ}

/-- In Charakteristik zwei verschwindet eine Summe genau bei gleichen Summanden. -/
private theorem cycl_add_eq_zero_iff (x y : Vec d) : x + y = 0 ↔ x = y := by
  have hs : ∀ v : Vec d, v + v = 0 := fun v =>
    funext fun i => (by decide : ∀ a : F, a + a = 0) (v i)
  constructor
  · intro h
    exact add_right_cancel (h.trans (hs y).symm)
  · intro h
    rw [h]
    exact hs y

/-- Allgemeine Reduktion: Hat die Probe zu `p` an jeder Stelle `x` den Wert
`r x (g x) (g (g x)) + g (g (g x))`, so zählt ihr Kern die Lösungen des
zyklischen Systems mit rechter Seite `r`. -/
private theorem cycl_triples_eq_solutions (g : BasisChange d)
    (r : Vec d → Vec d → Vec d → Vec d) (p : List Bool)
    (h : ∀ x : Vec d, probeFun g (coefficients p) x =
      r x (g x) (g (g x)) + g (g (g x))) :
    triples (fun x y z => g x = y ∧ g y = z ∧ g z = r x y z) = solutions g p := by
  -- Der Kern besteht genau aus den Startwerten, die das System schließen.
  have hk : ∀ x : Vec d, probeFun g (coefficients p) x = 0 ↔
      g (g (g x)) = r x (g x) (g (g x)) := by
    intro x
    rw [h x]
    exact (cycl_add_eq_zero_iff _ _).trans eq_comm
  -- Die erste Komponente jeder Lösung liegt im Kern.
  have hf : ∀ u : {u : Vec d × Vec d × Vec d //
      g u.1 = u.2.1 ∧ g u.2.1 = u.2.2 ∧ g u.2.2 = r u.1 u.2.1 u.2.2},
      probeFun g (coefficients p) u.1.1 = 0 := by
    rintro ⟨⟨x, y, z⟩, hy, hz, hr⟩
    change g x = y at hy
    change g y = z at hz
    subst hy
    subst hz
    exact (hk x).2 hr
  rw [solutions_card]
  change Nat.card {u : Vec d × Vec d × Vec d //
    g u.1 = u.2.1 ∧ g u.2.1 = u.2.2 ∧ g u.2.2 = r u.1 u.2.1 u.2.2} = _
  exact Nat.card_congr
    { toFun := fun u => ⟨u.1.1, hf u⟩
      invFun := fun x =>
        ⟨(x.1, g x.1, g (g x.1)), rfl, rfl, (hk x.1).1 x.2⟩
      left_inv := by
        rintro ⟨⟨x, y, z⟩, hy, hz, hr⟩
        change g x = y at hy
        change g y = z at hz
        subst hy
        subst hz
        rfl
      right_inv := fun x => Subtype.ext rfl }

/-- Das System mit `g z = x + y + z` gehört zum Polynom `1 + t + t² + t³`. -/
theorem triples_seven (g : BasisChange d) :
    triples (fun x y z => g x = y ∧ g y = z ∧ g z = x + y + z) =
      solutions g [true,true,true] := by
  refine cycl_triples_eq_solutions g (fun x y z => x + y + z) [true,true,true] ?_
  intro x
  simp [coefficients, probeFun, map_add, add_assoc]

/-- Das System mit `g z = x + y` gehört zum Polynom `1 + t + t³`. -/
theorem triples_three (g : BasisChange d) :
    triples (fun x y z => g x = y ∧ g y = z ∧ g z = x + y) =
      solutions g [true,true,false] := by
  refine cycl_triples_eq_solutions g (fun x y _ => x + y) [true,true,false] ?_
  intro x
  simp [coefficients, probeFun, map_add, add_assoc]

/-- Das System mit `g z = x + z` gehört zum Polynom `1 + t² + t³`. -/
theorem triples_five (g : BasisChange d) :
    triples (fun x y z => g x = y ∧ g y = z ∧ g z = x + z) =
      solutions g [true,false,true] := by
  refine cycl_triples_eq_solutions g (fun x _ z => x + z) [true,false,true] ?_
  intro x
  simp [coefficients, probeFun, map_add, add_assoc]

end Gruppen2048.Binary.Space
