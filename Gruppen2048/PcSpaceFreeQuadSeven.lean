module

public import Gruppen2048.PcSpaceFreeCompanion
public import Gruppen2048.PcSpaceSystems4

/-!
# Freie Quadrupel zum Block der Ordnung vier mit einem Fixvektor

Gezählt werden die Quadrupel `(x, y, z, w)`, bei denen `(x, y, z)` ein freies
Tripel zum zyklischen Block mit `g z = x + y + z` ist und `w` ein Fixvektor,
für den weder `w` noch `x + z + w` im verbotenen Raum `K` liegt.

Der Vektor `x + z` ist selbst ein Fixvektor außerhalb von `K`. Daher hat die
Faser über jedem zulässigen Tripel dieselbe Größe wie bei den freien Paaren,
und die gesuchte Anzahl ist ein Produkt.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {d : ℕ}

/-! ## Faserweise Zählung von Quadrupeln -/

open Classical in
/-- Tripel werden faserweise über der ersten Komponente gezählt. -/
private theorem freeQuad_triples_sum (P : Vec d → Vec d → Vec d → Prop) :
    triples P = ∑ x : Vec d, pairs (P x) := by
  -- Die Zahl der Paare als Summe über die Indikatorfunktion.
  have hp : ∀ Q : Vec d → Vec d → Prop,
      pairs Q = (∑ u : Vec d × Vec d, if Q u.1 u.2 then 1 else 0 : ℕ) := by
    intro Q
    unfold pairs
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  unfold triples
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun x _ => (hp (P x)).symm)

open Classical in
/-- Quadrupel werden faserweise über der ersten Komponente gezählt. -/
private theorem freeQuad_quads_sum (P : Vec d → Vec d → Vec d → Vec d → Prop) :
    quads P = ∑ x : Vec d, triples (P x) := by
  -- Die Zahl der Tripel als Summe über die Indikatorfunktion.
  have ht : ∀ Q : Vec d → Vec d → Vec d → Prop,
      triples Q =
        (∑ u : Vec d × Vec d × Vec d, if Q u.1 u.2.1 u.2.2 then 1 else 0 : ℕ) := by
    intro Q
    unfold triples
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  unfold quads
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun x _ => (ht (P x)).symm)

/-- Konstante Fasern über Paaren liefern ein Produkt für die Zahl der Tripel. -/
private theorem freeQuad_triples_of_const (P : Vec d → Vec d → Vec d → Prop)
    (Q : Vec d → Vec d → Prop) (c : ℕ)
    (hpos : ∀ x y, Q x y → singles (P x y) = c)
    (hneg : ∀ x y, ¬ Q x y → ∀ z, ¬ P x y z) :
    triples P = pairs Q * c := by
  rw [freeQuad_triples_sum P, freePair_pairs_sum Q, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  exact freePair_pairs_of_const (P x) (Q x) c (hpos x) (hneg x)

/-- Haben alle Fasern über den Tripeln mit `Q` dieselbe Größe `c` und sind alle
übrigen Fasern leer, so ist die Zahl der Quadrupel ein Produkt. -/
theorem freeQuad_fibers (P : Vec d → Vec d → Vec d → Vec d → Prop)
    (Q : Vec d → Vec d → Vec d → Prop) (c : ℕ)
    (hpos : ∀ x y z, Q x y z → singles (P x y z) = c)
    (hneg : ∀ x y z, ¬ Q x y z → ∀ w, ¬ P x y z w) :
    quads P = triples Q * c := by
  rw [freeQuad_quads_sum P, freeQuad_triples_sum Q, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  exact freeQuad_triples_of_const (P x) (Q x) c (hpos x) (hneg x)

/-! ## Der Fixvektor des zyklischen Blocks -/

/-- In Charakteristik zwei hebt sich jeder Vektor mit sich selbst weg. -/
private theorem freeQuad_add_self (v : Vec d) : v + v = 0 :=
  funext fun i => (by decide : ∀ a : F, a + a = 0) (v i)

variable (K : Plane d) (g : BasisChange d)

/-- Die Summe aus erstem und drittem Vektor des Blocks bleibt fest. -/
private theorem freeQuad_sum_fixed {x y z : Vec d}
    (hx : g x = y) (hz : g z = x + y + z) : g (x + z) = x + z := by
  have hadd : g (x + z) = g x + g z := map_add g x z
  rw [hadd, hx, hz, add_right_comm x y z, add_comm y (x + z + y),
    add_assoc (x + z) y y, freeQuad_add_self, add_zero]

/-! ## Die Zahl der freien Quadrupel -/

/-- Zahl der freien Quadrupel aus dem zyklischen Block mit `g z = x + y + z`
und einem zusätzlichen Fixvektor. -/
theorem free_quads_7 (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K) :
    quads (fun x y z w => (FreeTriple K x y z ∧ w ∉ K ∧ x + z + w ∉ K) ∧
      g x = y ∧ g y = z ∧ g z = x + y + z ∧ g w = w) =
    (solutions g [true,true,true] -
      singles (fun x => g (g (g x)) = x + g x + g (g x) ∧ x + g (g x) ∈ K)) *
    (singles (fun x => g x = x) - 2*singles (fun x => g x = x ∧ x ∈ K)) := by
  rw [← free_triples_seven K g hp]
  refine freeQuad_fibers _ _ _ ?_ ?_
  · intro x y z hQ
    obtain ⟨hf, hx, hy, hz⟩ := hQ
    -- Der Vektor `x + z` ist fest und liegt außerhalb von `K`.
    have hfix : g (x + z) = x + z := freeQuad_sum_fixed g hx hz
    have hout : x + z ∉ K := hf.2.2.1
    have hcard := freePair_fiber_card K g hfix hout
    -- Über einem zulässigen Tripel bleiben nur die Bedingungen an `w`.
    have he : singles (fun w => (FreeTriple K x y z ∧ w ∉ K ∧ x + z + w ∉ K) ∧
          g x = y ∧ g y = z ∧ g z = x + y + z ∧ g w = w) =
        singles (fun w => g w = w ∧ w ∉ K ∧ x + z + w ∉ K) :=
      freePair_singles_congr (fun w =>
        ⟨fun h => ⟨h.2.2.2.2, h.1.2.1, h.1.2.2⟩,
          fun h => ⟨⟨hf, h.2.1, h.2.2⟩, hx, hy, hz, h.1⟩⟩)
    have hc : singles (fun w => g w = w ∧ w ∉ K ∧ x + z + w ∉ K) =
        singles (fun x => g x = x) - 2 * singles (fun x => g x = x ∧ x ∈ K) := by
      omega
    exact he.trans hc
  · -- Über den übrigen Tripeln ist die Faser leer.
    intro x y z hQ w h
    exact hQ ⟨h.1.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

end Gruppen2048.Binary.Space
