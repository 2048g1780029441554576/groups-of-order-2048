module

public import Gruppen2048.PcSpaceSmall
public import Gruppen2048.PcSpacePair

/-!
# Produktformeln für Tripelzahlen

Zerfällt eine Bedingung an drei Vektoren in eine Bedingung an einen Vektor und
eine davon unabhängige Bedingung an ein Paar, so ist die Zahl der Tripel das
Produkt der beiden Einzelzahlen. Daraus folgen die Lösungszahlen für die
Konjugationsklassen der Basiswechsel in Dimension drei mit Blockzerlegung.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {d : ℕ}

/-! ## Zerlegung der Tripelmengen -/

/-- Tripel mit unabhängiger Bedingung an den ersten Vektor entsprechen Paaren
aus einem zulässigen Vektor und einem zulässigen Vektorpaar. -/
def tripleSplitLeftEquiv (P : Vec d → Prop) (Q : Vec d → Vec d → Prop) :
    {u : Vec d × Vec d × Vec d // P u.1 ∧ Q u.2.1 u.2.2} ≃
      {x : Vec d // P x} × {v : Vec d × Vec d // Q v.1 v.2} where
  toFun u := (⟨u.1.1, u.2.1⟩, ⟨u.1.2, u.2.2⟩)
  invFun w := ⟨(w.1.1, w.2.1), ⟨w.1.2, w.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Tripel mit unabhängiger Bedingung an den letzten Vektor entsprechen Paaren
aus einem zulässigen Vektorpaar und einem zulässigen Vektor. -/
def tripleSplitRightEquiv (Q : Vec d → Vec d → Prop) (P : Vec d → Prop) :
    {u : Vec d × Vec d × Vec d // Q u.1 u.2.1 ∧ P u.2.2} ≃
      {v : Vec d × Vec d // Q v.1 v.2} × {x : Vec d // P x} where
  toFun u := (⟨(u.1.1, u.1.2.1), u.2.1⟩, ⟨u.1.2.2, u.2.2⟩)
  invFun w := ⟨(w.1.1.1, w.1.1.2, w.2.1), ⟨w.1.2, w.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ## Produktformeln für beliebige Prädikate -/

/-- Produktformel bei Abspaltung des ersten Vektors. -/
theorem triples_split_left (P : Vec d → Prop) (Q : Vec d → Vec d → Prop) :
    triples (fun x y z => P x ∧ Q y z) = singles P * pairs Q := by
  change Nat.card {u : Vec d × Vec d × Vec d // P u.1 ∧ Q u.2.1 u.2.2} =
    Nat.card {x : Vec d // P x} * Nat.card {v : Vec d × Vec d // Q v.1 v.2}
  exact (Nat.card_congr (tripleSplitLeftEquiv P Q)).trans (Nat.card_prod _ _)

/-- Produktformel bei Abspaltung des letzten Vektors. -/
theorem triples_split_right (Q : Vec d → Vec d → Prop) (P : Vec d → Prop) :
    triples (fun x y z => Q x y ∧ P z) = pairs Q * singles P := by
  change Nat.card {u : Vec d × Vec d × Vec d // Q u.1 u.2.1 ∧ P u.2.2} =
    Nat.card {v : Vec d × Vec d // Q v.1 v.2} * Nat.card {x : Vec d // P x}
  exact (Nat.card_congr (tripleSplitRightEquiv Q P)).trans (Nat.card_prod _ _)

/-! ## Anwendung auf Basiswechsel -/

/-- Identische Wirkung: Alle drei Vektoren sind Fixvektoren von `g`. -/
theorem triples_id (g : BasisChange d) :
    triples (fun x y z => g x = x ∧ g y = y ∧ g z = z) =
      solutions g [true] ^ 3 := by
  calc
    triples (fun x y z => g x = x ∧ g y = y ∧ g z = z)
        = singles (fun x => g x = x) * pairs (fun y z => g y = y ∧ g z = z) :=
      triples_split_left (fun x => g x = x) (fun y z => g y = y ∧ g z = z)
    _ = solutions g [true] * (solutions g [true] * solutions g [true]) := by
      rw [singles_id g, pairs_id g]
    _ = solutions g [true] ^ 3 := (pow_three (solutions g [true])).symm

/-- Ein Fixvektor zusammen mit einem Block der Ordnung drei. -/
theorem triples_cycle (g : BasisChange d) :
    triples (fun x y z => g x = x ∧ g y = z ∧ g z = y + z) =
      solutions g [true] * solutions g [true, true] := by
  calc
    triples (fun x y z => g x = x ∧ g y = z ∧ g z = y + z)
        = singles (fun x => g x = x) *
            pairs (fun y z => g y = z ∧ g z = y + z) :=
      triples_split_left (fun x => g x = x) (fun y z => g y = z ∧ g z = y + z)
    _ = solutions g [true] * solutions g [true, true] := by
      rw [singles_id g, pairs_cycle g]

/-- Ein vertauschtes Vektorpaar zusammen mit einem Fixvektor. -/
theorem triples_swap (g : BasisChange d) :
    triples (fun x y z => g x = y ∧ g y = x ∧ g z = z) =
      solutions g [true, false] * solutions g [true] := by
  -- Umklammern, damit die Bedingung an das Paar `(x, y)` abgespalten werden kann.
  have h : (fun x y z : Vec d => g x = y ∧ g y = x ∧ g z = z) =
      (fun x y z : Vec d => (g x = y ∧ g y = x) ∧ g z = z) := by
    funext x y z
    exact propext and_assoc.symm
  calc
    triples (fun x y z => g x = y ∧ g y = x ∧ g z = z)
        = triples (fun x y z => (g x = y ∧ g y = x) ∧ g z = z) :=
      congrArg triples h
    _ = pairs (fun x y => g x = y ∧ g y = x) * singles (fun z => g z = z) :=
      triples_split_right (fun x y => g x = y ∧ g y = x) (fun z => g z = z)
    _ = solutions g [true, false] * solutions g [true] := by
      rw [pairs_swap g, singles_id g]

end Gruppen2048.Binary.Space
