module

public import Gruppen2048.PcSpaceQuad

/-!
# Produktformeln für Quadrupelzahlen

Zerfällt eine Bedingung an vier Vektoren in eine Bedingung an einen Vektor und
eine davon unabhängige Bedingung an ein Tripel, so ist die Zahl der Quadrupel
das Produkt der beiden Einzelzahlen. Daraus folgen die Lösungszahlen für
Basiswechsel, die in einen Fixvektor und einen Block der Größe drei zerfallen.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {d : ℕ}

/-! ## Zerlegung der Quadrupelmengen -/

/-- Quadrupel mit unabhängiger Bedingung an den ersten Vektor entsprechen Paaren
aus einem zulässigen Vektor und einem zulässigen Tripel. -/
private def quadSplitLeftEquiv (P : Vec d → Prop)
    (T : Vec d → Vec d → Vec d → Prop) :
    {u : Vec d × Vec d × Vec d × Vec d // P u.1 ∧ T u.2.1 u.2.2.1 u.2.2.2} ≃
      {x : Vec d // P x} × {v : Vec d × Vec d × Vec d // T v.1 v.2.1 v.2.2} where
  toFun u := (⟨u.1.1, u.2.1⟩, ⟨u.1.2, u.2.2⟩)
  invFun w := ⟨(w.1.1, w.2.1), ⟨w.1.2, w.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Quadrupel mit unabhängiger Bedingung an den letzten Vektor entsprechen Paaren
aus einem zulässigen Tripel und einem zulässigen Vektor. -/
private def quadSplitRightEquiv (T : Vec d → Vec d → Vec d → Prop)
    (P : Vec d → Prop) :
    {u : Vec d × Vec d × Vec d × Vec d // T u.1 u.2.1 u.2.2.1 ∧ P u.2.2.2} ≃
      {v : Vec d × Vec d × Vec d // T v.1 v.2.1 v.2.2} × {x : Vec d // P x} where
  toFun u := (⟨(u.1.1, u.1.2.1, u.1.2.2.1), u.2.1⟩, ⟨u.1.2.2.2, u.2.2⟩)
  invFun w := ⟨(w.1.1.1, w.1.1.2.1, w.1.1.2.2, w.2.1), ⟨w.1.2, w.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ## Produktformeln für beliebige Prädikate -/

/-- Produktformel bei Abspaltung des ersten Vektors. -/
private theorem quads_split_left (P : Vec d → Prop)
    (T : Vec d → Vec d → Vec d → Prop) :
    quads (fun x y z w => P x ∧ T y z w) = singles P * triples T := by
  change Nat.card {u : Vec d × Vec d × Vec d × Vec d //
      P u.1 ∧ T u.2.1 u.2.2.1 u.2.2.2} =
    Nat.card {x : Vec d // P x} *
      Nat.card {v : Vec d × Vec d × Vec d // T v.1 v.2.1 v.2.2}
  exact (Nat.card_congr (quadSplitLeftEquiv P T)).trans (Nat.card_prod _ _)

/-- Produktformel bei Abspaltung des letzten Vektors. -/
private theorem quads_split_right (T : Vec d → Vec d → Vec d → Prop)
    (P : Vec d → Prop) :
    quads (fun x y z w => T x y z ∧ P w) = triples T * singles P := by
  change Nat.card {u : Vec d × Vec d × Vec d × Vec d //
      T u.1 u.2.1 u.2.2.1 ∧ P u.2.2.2} =
    Nat.card {v : Vec d × Vec d × Vec d // T v.1 v.2.1 v.2.2} *
      Nat.card {x : Vec d // P x}
  exact (Nat.card_congr (quadSplitRightEquiv T P)).trans (Nat.card_prod _ _)

/-! ## Anwendung auf Basiswechsel -/

/-- Ein Fixvektor zusammen mit einem Block zum Polynom `1 + t + t³`. -/
theorem quads_6 (g : BasisChange d) :
    quads (fun x y z w => g x = x ∧ g y = z ∧ g z = w ∧ g w = y + z) =
      solutions g [true] * solutions g [true,true,false] := by
  calc
    quads (fun x y z w => g x = x ∧ g y = z ∧ g z = w ∧ g w = y + z)
        = singles (fun x => g x = x) *
            triples (fun y z w => g y = z ∧ g z = w ∧ g w = y + z) :=
      quads_split_left (fun x => g x = x)
        (fun y z w => g y = z ∧ g z = w ∧ g w = y + z)
    _ = solutions g [true] * solutions g [true,true,false] := by
      rw [singles_id g, triples_three g]

/-- Ein Fixvektor zusammen mit einem Block zum Polynom `1 + t² + t³`. -/
theorem quads_10 (g : BasisChange d) :
    quads (fun x y z w => g x = x ∧ g y = z ∧ g z = w ∧ g w = y + w) =
      solutions g [true] * solutions g [true,false,true] := by
  calc
    quads (fun x y z w => g x = x ∧ g y = z ∧ g z = w ∧ g w = y + w)
        = singles (fun x => g x = x) *
            triples (fun y z w => g y = z ∧ g z = w ∧ g w = y + w) :=
      quads_split_left (fun x => g x = x)
        (fun y z w => g y = z ∧ g z = w ∧ g w = y + w)
    _ = solutions g [true] * solutions g [true,false,true] := by
      rw [singles_id g, triples_five g]

/-- Ein Block zum Polynom `1 + t + t² + t³` zusammen mit einem Fixvektor. -/
theorem quads_7 (g : BasisChange d) :
    quads (fun x y z w => g x = y ∧ g y = z ∧ g z = x + y + z ∧ g w = w) =
      solutions g [true,true,true] * solutions g [true] := by
  -- Umklammern, damit die Bedingung an das Tripel `(x, y, z)` abgespalten wird.
  have h : (fun x y z w : Vec d =>
        g x = y ∧ g y = z ∧ g z = x + y + z ∧ g w = w) =
      (fun x y z w : Vec d =>
        (g x = y ∧ g y = z ∧ g z = x + y + z) ∧ g w = w) := by
    funext x y z w
    exact propext
      ⟨fun u => ⟨⟨u.1, u.2.1, u.2.2.1⟩, u.2.2.2⟩,
        fun u => ⟨u.1.1, u.1.2.1, u.1.2.2, u.2⟩⟩
  calc
    quads (fun x y z w => g x = y ∧ g y = z ∧ g z = x + y + z ∧ g w = w)
        = quads (fun x y z w =>
            (g x = y ∧ g y = z ∧ g z = x + y + z) ∧ g w = w) :=
      congrArg quads h
    _ = triples (fun x y z => g x = y ∧ g y = z ∧ g z = x + y + z) *
          singles (fun w => g w = w) :=
      quads_split_right (fun x y z => g x = y ∧ g y = z ∧ g z = x + y + z)
        (fun w => g w = w)
    _ = solutions g [true,true,true] * solutions g [true] := by
      rw [triples_seven g, singles_id g]

end Gruppen2048.Binary.Space
