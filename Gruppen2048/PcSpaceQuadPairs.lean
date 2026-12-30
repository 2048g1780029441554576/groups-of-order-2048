module

public import Gruppen2048.PcSpaceQuad

/-!
# Produktformeln für Quadrupelzahlen

Zerfällt eine Bedingung an vier Vektoren in zwei unabhängige Bedingungen an je
ein Paar, so ist die Zahl der Quadrupel das Produkt der beiden Paarzahlen.
Daraus folgen die Lösungszahlen für diejenigen Konjugationsklassen der
Basiswechsel in Dimension vier, die in zwei Zweierblöcke zerfallen.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {d : ℕ}

/-! ## Zerlegung der Quadrupelmengen -/

/-- Quadrupel mit unabhängigen Bedingungen an die ersten und die letzten beiden
Vektoren entsprechen Paaren aus zwei zulässigen Vektorpaaren. -/
private def quadSplitEquiv (P Q : Vec d → Vec d → Prop) :
    {u : Vec d × Vec d × Vec d × Vec d // P u.1 u.2.1 ∧ Q u.2.2.1 u.2.2.2} ≃
      {v : Vec d × Vec d // P v.1 v.2} × {w : Vec d × Vec d // Q w.1 w.2} where
  toFun u := (⟨(u.1.1, u.1.2.1), u.2.1⟩, ⟨u.1.2.2, u.2.2⟩)
  invFun w := ⟨(w.1.1.1, w.1.1.2, w.2.1), ⟨w.1.2, w.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Produktformel bei Zerlegung in zwei Vektorpaare. -/
private theorem quads_split (P Q : Vec d → Vec d → Prop) :
    quads (fun x y z w => P x y ∧ Q z w) = pairs P * pairs Q := by
  change Nat.card {u : Vec d × Vec d × Vec d × Vec d //
      P u.1 u.2.1 ∧ Q u.2.2.1 u.2.2.2} =
    Nat.card {v : Vec d × Vec d // P v.1 v.2} *
      Nat.card {w : Vec d × Vec d // Q w.1 w.2}
  exact (Nat.card_congr (quadSplitEquiv P Q)).trans (Nat.card_prod _ _)

/-- Produktformel für vier rechtsgeklammerte Bedingungen, von denen die ersten
beiden nur das erste und die letzten beiden nur das zweite Paar betreffen. -/
private theorem quads_split_four (A B C D : Vec d → Vec d → Prop) :
    quads (fun x y z w => A x y ∧ B x y ∧ C z w ∧ D z w) =
      pairs (fun x y => A x y ∧ B x y) * pairs (fun z w => C z w ∧ D z w) := by
  -- Umklammern, damit die Bedingungen an die beiden Paare getrennt stehen.
  have h : (fun x y z w : Vec d => A x y ∧ B x y ∧ C z w ∧ D z w) =
      (fun x y z w : Vec d => (A x y ∧ B x y) ∧ (C z w ∧ D z w)) := by
    funext x y z w
    exact propext and_assoc.symm
  exact (congrArg quads h).trans
    (quads_split (fun x y => A x y ∧ B x y) (fun z w => C z w ∧ D z w))

/-! ## Anwendung auf Basiswechsel -/

/-- Identische Wirkung: Alle vier Vektoren sind Fixvektoren von `g`. -/
theorem quads_id (g : BasisChange d) :
    quads (fun x y z w => g x = x ∧ g y = y ∧ g z = z ∧ g w = w) =
      solutions g [true] ^ 4 := by
  calc
    quads (fun x y z w => g x = x ∧ g y = y ∧ g z = z ∧ g w = w)
        = pairs (fun x y => g x = x ∧ g y = y) *
            pairs (fun z w => g z = z ∧ g w = w) :=
      quads_split_four (fun x _ => g x = x) (fun _ y => g y = y)
        (fun z _ => g z = z) (fun _ w => g w = w)
    _ = (solutions g [true] * solutions g [true]) *
          (solutions g [true] * solutions g [true]) := by
      rw [pairs_id g]
    _ = solutions g [true] ^ 4 := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]

/-- Zwei Fixvektoren zusammen mit einem Block der Ordnung drei. -/
theorem quads_12 (g : BasisChange d) :
    quads (fun x y z w => g x = x ∧ g y = y ∧ g z = w ∧ g w = z + w) =
      (solutions g [true] * solutions g [true]) * solutions g [true,true] := by
  calc
    quads (fun x y z w => g x = x ∧ g y = y ∧ g z = w ∧ g w = z + w)
        = pairs (fun x y => g x = x ∧ g y = y) *
            pairs (fun z w => g z = w ∧ g w = z + w) :=
      quads_split_four (fun x _ => g x = x) (fun _ y => g y = y)
        (fun z w => g z = w) (fun z w => g w = z + w)
    _ = (solutions g [true] * solutions g [true]) * solutions g [true,true] := by
      rw [pairs_id g, pairs_cycle g]

/-- Ein vertauschtes Vektorpaar zusammen mit zwei Fixvektoren. -/
theorem quads_swap (g : BasisChange d) :
    quads (fun x y z w => g x = y ∧ g y = x ∧ g z = z ∧ g w = w) =
      solutions g [true,false] * (solutions g [true] * solutions g [true]) := by
  calc
    quads (fun x y z w => g x = y ∧ g y = x ∧ g z = z ∧ g w = w)
        = pairs (fun x y => g x = y ∧ g y = x) *
            pairs (fun z w => g z = z ∧ g w = w) :=
      quads_split_four (fun x y => g x = y) (fun x y => g y = x)
        (fun z _ => g z = z) (fun _ w => g w = w)
    _ = solutions g [true,false] * (solutions g [true] * solutions g [true]) := by
      rw [pairs_swap g, pairs_id g]

/-- Zwei vertauschte Vektorpaare. -/
theorem quads_double (g : BasisChange d) :
    quads (fun x y z w => g x = y ∧ g y = x ∧ g z = w ∧ g w = z) =
      solutions g [true,false] * solutions g [true,false] := by
  calc
    quads (fun x y z w => g x = y ∧ g y = x ∧ g z = w ∧ g w = z)
        = pairs (fun x y => g x = y ∧ g y = x) *
            pairs (fun z w => g z = w ∧ g w = z) :=
      quads_split_four (fun x y => g x = y) (fun x y => g y = x)
        (fun z w => g z = w) (fun z w => g w = z)
    _ = solutions g [true,false] * solutions g [true,false] := by
      rw [pairs_swap g]

/-- Ein vertauschtes Vektorpaar zusammen mit einem Block der Ordnung drei. -/
theorem quads_mixed (g : BasisChange d) :
    quads (fun x y z w => g x = y ∧ g y = x ∧ g z = w ∧ g w = z + w) =
      solutions g [true,false] * solutions g [true,true] := by
  calc
    quads (fun x y z w => g x = y ∧ g y = x ∧ g z = w ∧ g w = z + w)
        = pairs (fun x y => g x = y ∧ g y = x) *
            pairs (fun z w => g z = w ∧ g w = z + w) :=
      quads_split_four (fun x y => g x = y) (fun x y => g y = x)
        (fun z w => g z = w) (fun z w => g w = z + w)
    _ = solutions g [true,false] * solutions g [true,true] := by
      rw [pairs_swap g, pairs_cycle g]

/-- Zwei Blöcke der Ordnung drei. -/
theorem quads_cycle (g : BasisChange d) :
    quads (fun x y z w => g x = y ∧ g y = x + y ∧ g z = w ∧ g w = z + w) =
      solutions g [true,true] * solutions g [true,true] := by
  calc
    quads (fun x y z w => g x = y ∧ g y = x + y ∧ g z = w ∧ g w = z + w)
        = pairs (fun x y => g x = y ∧ g y = x + y) *
            pairs (fun z w => g z = w ∧ g w = z + w) :=
      quads_split_four (fun x y => g x = y) (fun x y => g y = x + y)
        (fun z w => g z = w) (fun z w => g w = z + w)
    _ = solutions g [true,true] * solutions g [true,true] := by
      rw [pairs_cycle g]

end Gruppen2048.Binary.Space
