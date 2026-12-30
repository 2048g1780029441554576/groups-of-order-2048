module

public import Gruppen2048.PcSpaceFreeCompanion
public import Gruppen2048.PcSpaceSystems4

/-!
# Freie Quadrupel aus einem Fixvektor und einem irreduziblen Dreierblock

Gezählt werden Quadrupel `(x, y, z, w)`, bei denen `x` ein Fixvektor außerhalb
von `K` ist und `(y, z, w)` ein freies Tripel zu einem Block der Größe drei.
Beide Bedingungen sind voneinander unabhängig, daher ist die gesuchte Zahl das
Produkt der beiden Einzelzahlen.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {d : ℕ}

/-- Quadrupel mit unabhängiger Bedingung an den ersten Vektor entsprechen Paaren
aus einem zulässigen Vektor und einem zulässigen Tripel. -/
private def freeQuadSplitEquiv (P : Vec d → Prop)
    (T : Vec d → Vec d → Vec d → Prop) :
    {u : Vec d × Vec d × Vec d × Vec d // P u.1 ∧ T u.2.1 u.2.2.1 u.2.2.2} ≃
      {x : Vec d // P x} × {v : Vec d × Vec d × Vec d // T v.1 v.2.1 v.2.2} where
  toFun u := (⟨u.1.1, u.2.1⟩, ⟨u.1.2, u.2.2⟩)
  invFun w := ⟨(w.1.1, w.2.1), ⟨w.1.2, w.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Produktformel bei Abspaltung des ersten Vektors. -/
private theorem freeQuad_split (P : Vec d → Prop)
    (T : Vec d → Vec d → Vec d → Prop) :
    quads (fun x y z w => P x ∧ T y z w) = singles P * triples T := by
  change Nat.card {u : Vec d × Vec d × Vec d × Vec d //
      P u.1 ∧ T u.2.1 u.2.2.1 u.2.2.2} =
    Nat.card {x : Vec d // P x} *
      Nat.card {v : Vec d × Vec d × Vec d // T v.1 v.2.1 v.2.2}
  exact (Nat.card_congr (freeQuadSplitEquiv P T)).trans (Nat.card_prod _ _)

/-- Die Fixvektoren außerhalb von `K` bilden das Komplement der Fixvektoren
in `K`. -/
private theorem freeQuad_fixed_compl (K : Plane d) (g : BasisChange d) :
    singles (fun x => g x = x ∧ x ∉ K) =
      singles (fun x => g x = x) - singles (fun x => g x = x ∧ x ∈ K) := by
  have hs : singles (fun x => g x = x) =
      singles (fun x => g x = x ∧ x ∈ K) + singles (fun x => g x = x ∧ x ∉ K) :=
    freePair_singles_split (fun x => g x = x) (fun x => x ∈ K)
  omega

/-- Gemeinsame Produktformel für einen Fixvektor außerhalb von `K` und ein freies
Tripel, dessen letzte Gleichung durch `r` gegeben ist. -/
private theorem freeQuad_product (K : Plane d) (g : BasisChange d)
    (r : Vec d → Vec d → Vec d → Vec d) :
    quads (fun x y z w => (x ∉ K ∧ FreeTriple K y z w) ∧
        g x = x ∧ g y = z ∧ g z = w ∧ g w = r y z w) =
      (singles (fun x => g x = x) - singles (fun x => g x = x ∧ x ∈ K)) *
        triples (fun y z w => FreeTriple K y z w ∧
          g y = z ∧ g z = w ∧ g w = r y z w) := by
  -- Umordnen, damit die Bedingung an `x` abgespalten werden kann.
  have h : (fun x y z w : Vec d => (x ∉ K ∧ FreeTriple K y z w) ∧
        g x = x ∧ g y = z ∧ g z = w ∧ g w = r y z w) =
      (fun x y z w : Vec d => (g x = x ∧ x ∉ K) ∧
        (FreeTriple K y z w ∧ g y = z ∧ g z = w ∧ g w = r y z w)) := by
    funext x y z w
    exact propext
      ⟨fun u => ⟨⟨u.2.1, u.1.1⟩, u.1.2, u.2.2⟩,
        fun u => ⟨⟨u.1.2, u.2.1⟩, u.1.1, u.2.2⟩⟩
  calc
    quads (fun x y z w => (x ∉ K ∧ FreeTriple K y z w) ∧
        g x = x ∧ g y = z ∧ g z = w ∧ g w = r y z w)
        = quads (fun x y z w => (g x = x ∧ x ∉ K) ∧
            (FreeTriple K y z w ∧ g y = z ∧ g z = w ∧ g w = r y z w)) :=
      congrArg quads h
    _ = singles (fun x => g x = x ∧ x ∉ K) *
          triples (fun y z w => FreeTriple K y z w ∧
            g y = z ∧ g z = w ∧ g w = r y z w) :=
      freeQuad_split (fun x => g x = x ∧ x ∉ K)
        (fun y z w => FreeTriple K y z w ∧ g y = z ∧ g z = w ∧ g w = r y z w)
    _ = (singles (fun x => g x = x) - singles (fun x => g x = x ∧ x ∈ K)) *
          triples (fun y z w => FreeTriple K y z w ∧
            g y = z ∧ g z = w ∧ g w = r y z w) := by
      rw [freeQuad_fixed_compl K g]

/-- Freie Quadrupel aus einem Fixvektor und einem Block zum Polynom
`1 + t + t³`. -/
theorem free_quads_6 (K : Plane d) (g : BasisChange d)
    (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K) :
    quads (fun x y z w => (x ∉ K ∧ FreeTriple K y z w) ∧
        g x = x ∧ g y = z ∧ g z = w ∧ g w = y + z) =
      (singles (fun x => g x = x) - singles (fun x => g x = x ∧ x ∈ K)) *
        (solutions g [true,true,false] -
          singles (fun x => g (g (g x)) = x + g x ∧ x ∈ K)) := by
  calc
    quads (fun x y z w => (x ∉ K ∧ FreeTriple K y z w) ∧
        g x = x ∧ g y = z ∧ g z = w ∧ g w = y + z)
        = (singles (fun x => g x = x) - singles (fun x => g x = x ∧ x ∈ K)) *
            triples (fun y z w => FreeTriple K y z w ∧
              g y = z ∧ g z = w ∧ g w = y + z) :=
      freeQuad_product K g (fun y z _ => y + z)
    _ = (singles (fun x => g x = x) - singles (fun x => g x = x ∧ x ∈ K)) *
          (solutions g [true,true,false] -
            singles (fun x => g (g (g x)) = x + g x ∧ x ∈ K)) := by
      rw [free_triples_three K g hp]

/-- Freie Quadrupel aus einem Fixvektor und einem Block zum Polynom
`1 + t² + t³`. -/
theorem free_quads_10 (K : Plane d) (g : BasisChange d)
    (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K) :
    quads (fun x y z w => (x ∉ K ∧ FreeTriple K y z w) ∧
        g x = x ∧ g y = z ∧ g z = w ∧ g w = y + w) =
      (singles (fun x => g x = x) - singles (fun x => g x = x ∧ x ∈ K)) *
        (solutions g [true,false,true] -
          singles (fun x => g (g (g x)) = x + g (g x) ∧ x ∈ K)) := by
  calc
    quads (fun x y z w => (x ∉ K ∧ FreeTriple K y z w) ∧
        g x = x ∧ g y = z ∧ g z = w ∧ g w = y + w)
        = (singles (fun x => g x = x) - singles (fun x => g x = x ∧ x ∈ K)) *
            triples (fun y z w => FreeTriple K y z w ∧
              g y = z ∧ g z = w ∧ g w = y + w) :=
      freeQuad_product K g (fun y _ w => y + w)
    _ = (singles (fun x => g x = x) - singles (fun x => g x = x ∧ x ∈ K)) *
          (solutions g [true,false,true] -
            singles (fun x => g (g (g x)) = x + g (g x) ∧ x ∈ K)) := by
      rw [free_triples_five K g hp]

end Gruppen2048.Binary.Space
