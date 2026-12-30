module

public import Gruppen2048.PcSpaceFreeCompanion
public import Gruppen2048.PcSpaceSystems4
public import Gruppen2048.PcSpaceQuadCycl

/-!
# Freie Lösungen der zyklischen Systeme auf Quadrupeln

Ein System `g x = y`, `g y = z`, `g z = w`, `g w = r x y z w` ist durch `x`
bestimmt. Verlangt man zusätzlich, dass eine feste Summe `A x y z w` nicht im
verbotenen Raum `K` liegt, so sind von allen Lösungen genau diejenigen
abzuziehen, deren Startvektor diese Summe nach `K` führt.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {d : ℕ}

/-- Quadrupel entlang einer Bahn von `g` werden durch den Startvektor gezählt. -/
private theorem freeQuad_first_only (g : BasisChange d)
    (P : Vec d → Vec d → Vec d → Vec d → Prop) :
    quads (fun x y z w => P x y z w ∧ g x = y ∧ g y = z ∧ g z = w) =
      singles (fun x => P x (g x) (g (g x)) (g (g (g x)))) := by
  -- Die Bedingung überträgt sich auf die Bahn des Startvektors.
  have hf : ∀ u : {u : Vec d × Vec d × Vec d × Vec d //
      P u.1 u.2.1 u.2.2.1 u.2.2.2 ∧
        g u.1 = u.2.1 ∧ g u.2.1 = u.2.2.1 ∧ g u.2.2.1 = u.2.2.2},
      P u.1.1 (g u.1.1) (g (g u.1.1)) (g (g (g u.1.1))) := by
    rintro ⟨⟨x, y, z, w⟩, h, hy, hz, hw⟩
    change P x y z w at h
    change g x = y at hy
    change g y = z at hz
    change g z = w at hw
    subst hy
    subst hz
    subst hw
    exact h
  unfold quads singles
  exact Nat.card_congr
    { toFun := fun u => ⟨u.1.1, hf u⟩
      invFun := fun x =>
        ⟨(x.1, g x.1, g (g x.1), g (g (g x.1))), x.2, rfl, rfl, rfl⟩
      left_inv := by
        rintro ⟨⟨x, y, z, w⟩, h, hy, hz, hw⟩
        change g x = y at hy
        change g y = z at hz
        change g z = w at hw
        subst hy
        subst hz
        subst hw
        rfl
      right_inv := fun x => Subtype.ext rfl }

/-- Allgemeine Reduktion: Von allen Lösungen des zyklischen Systems werden
diejenigen abgezogen, bei denen die Summe `A` in `K` liegt. -/
private theorem freeQuad_restricted (K : Plane d) (g : BasisChange d)
    (r A : Vec d → Vec d → Vec d → Vec d → Vec d) (p : List Bool)
    (ht : quads (fun x y z w => g x = y ∧ g y = z ∧ g z = w ∧ g w = r x y z w) =
      solutions g p) :
    quads (fun x y z w => (A x y z w ∉ K) ∧
        g x = y ∧ g y = z ∧ g z = w ∧ g w = r x y z w) =
      solutions g p -
        singles (fun x => g (g (g (g x))) = r x (g x) (g (g x)) (g (g (g x))) ∧
          A x (g x) (g (g x)) (g (g (g x))) ∈ K) := by
  -- Die Schlussgleichung wird nach vorn gezogen.
  have h1 : quads (fun x y z w =>
        g w = r x y z w ∧ g x = y ∧ g y = z ∧ g z = w) =
      quads (fun x y z w => g x = y ∧ g y = z ∧ g z = w ∧ g w = r x y z w) := by
    apply congrArg quads
    funext x y z w
    exact propext
      ⟨fun h => ⟨h.2.1, h.2.2.1, h.2.2.2, h.1⟩,
        fun h => ⟨h.2.2.2, h.1, h.2.1, h.2.2.1⟩⟩
  -- Alle Lösungen, gezählt über den Startvektor.
  have he : singles (fun x =>
        g (g (g (g x))) = r x (g x) (g (g x)) (g (g (g x)))) = solutions g p :=
    (freeQuad_first_only g (fun x y z w => g w = r x y z w)).symm.trans
      (h1.trans ht)
  -- Dasselbe Umordnen mit der Freiheitsbedingung.
  have h2 : quads (fun x y z w => (A x y z w ∉ K) ∧
        g x = y ∧ g y = z ∧ g z = w ∧ g w = r x y z w) =
      quads (fun x y z w => (g w = r x y z w ∧ A x y z w ∉ K) ∧
        g x = y ∧ g y = z ∧ g z = w) := by
    apply congrArg quads
    funext x y z w
    exact propext
      ⟨fun h => ⟨⟨h.2.2.2.2, h.1⟩, h.2.1, h.2.2.1, h.2.2.2.1⟩,
        fun h => ⟨h.1.2, h.2.1, h.2.2.1, h.2.2.2, h.1.1⟩⟩
  have h3 : quads (fun x y z w => (g w = r x y z w ∧ A x y z w ∉ K) ∧
        g x = y ∧ g y = z ∧ g z = w) =
      singles (fun x => g (g (g (g x))) = r x (g x) (g (g x)) (g (g (g x))) ∧
        A x (g x) (g (g x)) (g (g (g x))) ∉ K) :=
    freeQuad_first_only g (fun x y z w => g w = r x y z w ∧ A x y z w ∉ K)
  -- Zerlegung der Startvektoren nach der Lage von `A`.
  have h4 : singles (fun x =>
        g (g (g (g x))) = r x (g x) (g (g x)) (g (g (g x)))) =
      singles (fun x => g (g (g (g x))) = r x (g x) (g (g x)) (g (g (g x))) ∧
        A x (g x) (g (g x)) (g (g (g x))) ∈ K) +
      singles (fun x => g (g (g (g x))) = r x (g x) (g (g x)) (g (g (g x))) ∧
        A x (g x) (g (g x)) (g (g (g x))) ∉ K) :=
    freePair_singles_split
      (fun x => g (g (g (g x))) = r x (g x) (g (g x)) (g (g (g x))))
      (fun x => A x (g x) (g (g x)) (g (g (g x))) ∈ K)
  rw [h2, h3, ← he, h4, Nat.add_sub_cancel_left]

variable (K : Plane d) (g : BasisChange d)

/-- Freie Lösungen zum Polynom `1 + t⁴`: Es entscheidet die Summe aller
vier Vektoren. -/
theorem free_quads_c1 :
    quads (fun x y z w => (x + y + z + w ∉ K) ∧
        g x = y ∧ g y = z ∧ g z = w ∧ g w = x) =
      solutions g [true,false,false,false] -
        singles (fun x => g (g (g (g x))) = x ∧
          x + g x + g (g x) + g (g (g x)) ∈ K) :=
  freeQuad_restricted K g (fun x _ _ _ => x) (fun x y z w => x + y + z + w)
    [true,false,false,false] (quads_c1 g)

/-- Freie Lösungen zum Polynom `1 + t² + t⁴`: Es entscheidet die Summe der
ersten drei Vektoren. -/
theorem free_quads_c5 :
    quads (fun x y z w => (x + y + z ∉ K) ∧
        g x = y ∧ g y = z ∧ g z = w ∧ g w = x + z) =
      solutions g [true,false,true,false] -
        singles (fun x => g (g (g (g x))) = x + g (g x) ∧
          x + g x + g (g x) ∈ K) :=
  freeQuad_restricted K g (fun x _ z _ => x + z) (fun x y z _ => x + y + z)
    [true,false,true,false] (quads_c5 g)

/-- Freie Lösungen zum Polynom `1 + t + t⁴`: Es entscheidet der Startvektor. -/
theorem free_quads_c3 :
    quads (fun x y z w => (x ∉ K) ∧
        g x = y ∧ g y = z ∧ g z = w ∧ g w = x + y) =
      solutions g [true,true,false,false] -
        singles (fun x => g (g (g (g x))) = x + g x ∧ x ∈ K) :=
  freeQuad_restricted K g (fun x y _ _ => x + y) (fun x _ _ _ => x)
    [true,true,false,false] (quads_c3 g)

/-- Freie Lösungen zum Polynom `1 + t³ + t⁴`: Es entscheidet der Startvektor. -/
theorem free_quads_c9 :
    quads (fun x y z w => (x ∉ K) ∧
        g x = y ∧ g y = z ∧ g z = w ∧ g w = x + w) =
      solutions g [true,false,false,true] -
        singles (fun x => g (g (g (g x))) = x + g (g (g x)) ∧ x ∈ K) :=
  freeQuad_restricted K g (fun x _ _ w => x + w) (fun x _ _ _ => x)
    [true,false,false,true] (quads_c9 g)

/-- Freie Lösungen zum Polynom `1 + t + t² + t³ + t⁴`: Es entscheidet der
Startvektor. -/
theorem free_quads_c15 :
    quads (fun x y z w => (x ∉ K) ∧
        g x = y ∧ g y = z ∧ g z = w ∧ g w = x + y + z + w) =
      solutions g [true,true,true,true] -
        singles (fun x => g (g (g (g x))) =
          x + g x + g (g x) + g (g (g x)) ∧ x ∈ K) :=
  freeQuad_restricted K g (fun x y z w => x + y + z + w) (fun x _ _ _ => x)
    [true,true,true,true] (quads_c15 g)

end Gruppen2048.Binary.Space
