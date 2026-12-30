module

public import Gruppen2048.PcRankCert

/-!
# Geordnetes Ergänzen von Maskenbasen

Der zuletzt gewählte Vektor steht vorne. Er ist der kleinste Vertreter
seiner Nebenklasse nach dem zuvor gewählten Unterraum.
-/

@[expose] public section

namespace Gruppen2048.PC

def growGreedy (vs bs : List ℕ) : List (List ℕ) :=
  (vs.filter fun a => (bs.all fun b => decide (b < a)) &&
    ((combos bs).tail.all fun x => decide (a < (a ^^^ x)))).map fun a => a :: bs

def greedyBases (vs : List ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k+1 => (greedyBases vs k).flatMap (growGreedy vs)

def PrefixOfLines (l bs : List ℕ) : Prop :=
  (∀ a ∈ bs, a ∈ l) ∧ (∀ a ∈ bs, ∀ b ∈ l, b ∉ combos bs → a < b) ∧
    (∀ x ∈ (combos bs).tail, x ∈ l)

end Gruppen2048.PC
