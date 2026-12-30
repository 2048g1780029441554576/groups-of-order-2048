module

public import Gruppen2048.CubicMoves

/-! Die Klassen der Basistripel unter Basiswechseln. Jeder Isomorphietyp mit
drei vorgegebenen Schichten liegt über genau einer solchen Klasse, und jeder
Vertreter der Klasse trägt alle Typen, die über ihr liegen. Damit lässt sich
die Zählung der Typen auf die einzelnen Basisklassen verteilen. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Datum

variable {d e h : ℕ} {A D J : Datum d e h} {g k : Changes3 d e h}
  {a b c : Pair d → Vec h}

/-- Zwei Tripel sind verwandt, wenn ein Basiswechsel sie ineinander überführt. -/
def baseRel (d e h : ℕ) : Setoid (Datum d e h) where
  r := fun A D : Datum d e h => ∃ g : Changes3 d e h, A.Admits D g
  iseqv := {
    refl := fun A => ⟨1, Admits.refl A⟩
    symm := by
      rintro A D ⟨g, p⟩
      exact ⟨g⁻¹, Admits.symm p⟩
    trans := by
      rintro A D J ⟨g, p⟩ ⟨k, q⟩
      exact ⟨k * g, Admits.trans p q⟩ }

/-- Die Klassen der Tripel unter Basiswechseln. -/
abbrev BaseTypes (d e h : ℕ) := Quotient (baseRel d e h)

/-- Die Klasse eines Tripels. -/
def baseClass (A : Datum d e h) : BaseTypes d e h := Quotient.mk _ A

/-- Gleichheit der Klassen bedeutet die Existenz eines zulässigen Basiswechsels. -/
theorem baseClass_eq (A D : Datum d e h) :
    A.baseClass = D.baseClass ↔ ∃ g, A.Admits D g := by
  constructor
  · intro p
    have hp : Quotient.mk (baseRel d e h) A = Quotient.mk (baseRel d e h) D := p
    have hq := Quotient.exact hp
    exact hq
  · intro p
    have hp : Quotient.mk (baseRel d e h) A = Quotient.mk (baseRel d e h) D :=
      Quotient.sound p
    exact hp

/-- Ein zulässiger Basiswechsel erhält die Klasse. -/
theorem Admits.baseClass_eq (p : A.Admits D g) : A.baseClass = D.baseClass :=
  (Datum.baseClass_eq A D).mpr ⟨g, p⟩

/-- Es gibt nur endlich viele Basisklassen. -/
instance baseTypes_finite (d e h : ℕ) : Finite (BaseTypes d e h) :=
  Finite.of_surjective (fun A : Datum d e h => Quotient.mk (baseRel d e h) A)
    (fun t => Quotient.exists_rep t)

/-- Die Verwandtschaft von Marken, ausgedrückt durch Basiswechsel. -/
theorem related_iff (p q : Label d e h) :
    Label.Related p q ↔ ∃ g : Changes3 d e h, p.1.Sends q.1 g p.2 q.2 := by
  constructor
  · rintro ⟨P, Q, Z, f, l, m⟩
    exact ⟨(P, Q, Z), f, l, m⟩
  · rintro ⟨g, f, l, m⟩
    exact ⟨g.1, g.2.1, g.2.2, f, l, m⟩

/-- Zwei Marken bestimmen genau dann denselben Typ, wenn ein Basiswechsel
die Parameter ineinander überführt. -/
theorem type_eq_iff (A D : Datum d e h) (a b : Pair d → Vec h) :
    Quotient.mk (Label.rel d e h) (A, a) = Quotient.mk (Label.rel d e h) (D, b) ↔
      ∃ g : Changes3 d e h, A.Sends D g a b := by
  constructor
  · intro p
    have hp := Quotient.exact p
    have hr : Label.Related (A, a) (D, b) := hp
    exact (related_iff (A, a) (D, b)).mp hr
  · intro p
    have hr : Label.Related (A, a) (D, b) := (related_iff (A, a) (D, b)).mpr p
    exact Quotient.sound hr

/-- Die Abbildung eines Isomorphietyps auf die Klasse seines Tripels. -/
def project : Label.Types d e h → BaseTypes d e h :=
  Quotient.lift (fun p : Label d e h => p.1.baseClass) (by
    intro p q hp
    have hr : Label.Related p q := hp
    obtain ⟨g, hs⟩ := (related_iff p q).mp hr
    exact (baseClass_eq p.1 q.1).mpr ⟨g, Sends.admits hs⟩)

theorem project_mk (p : Label d e h) :
    project (Quotient.mk (Label.rel d e h) p) = p.1.baseClass := rfl

/-- Jeder Typ über der Klasse von `A` besitzt eine Marke mit erster
Komponente `A`. -/
theorem choose_in_class (A : Datum d e h) (t : Label.Types d e h)
    (ht : project t = A.baseClass) :
    ∃ a : Pair d → Vec h, Quotient.mk (Label.rel d e h) (A, a) = t := by
  obtain ⟨⟨D, b⟩, rfl⟩ := Quotient.exists_rep t
  have hd : D.baseClass = A.baseClass := ht
  obtain ⟨g, p⟩ := (baseClass_eq D A).mp hd
  obtain ⟨a, hs⟩ := Admits.sends p b
  exact ⟨a, ((type_eq_iff D A b a).mpr ⟨g, hs⟩).symm⟩

/-- Die Faser über der Klasse von `A` besteht genau aus den Typen der
Marken über `A`. -/
theorem fiber_iff (A : Datum d e h) (t : Label.Types d e h) :
    project t = A.baseClass ↔
      ∃ a : Pair d → Vec h, Quotient.mk (Label.rel d e h) (A, a) = t := by
  constructor
  · exact choose_in_class A t
  · rintro ⟨a, rfl⟩
    exact project_mk (A, a)

/-- Über jeder Basisklasse liegt mindestens ein Isomorphietyp. -/
theorem project_onto :
    Function.Surjective (project : Label.Types d e h → BaseTypes d e h) := by
  intro t
  obtain ⟨A, rfl⟩ := Quotient.exists_rep t
  exact ⟨Quotient.mk (Label.rel d e h) (A, fun _ => 0), project_mk (A, fun _ => 0)⟩

end Gruppen2048.Binary.Third.Datum
