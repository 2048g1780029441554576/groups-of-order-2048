module

public import Gruppen2048.PcSpaceFreeTwo
public import Gruppen2048.PcSpaceSystems4

/-!
# Freie Quadrupel zu zerfallenden Blöcken

Gezählt werden Quadrupel `(x, y, z, w)`, deren Paare `(x, y)` und `(z, w)`
jeweils modulo `K` frei sind und auf denen der Basiswechsel `g` blockweise
wirkt. Da sich die Bedingungen an die beiden Paare nicht berühren, ist die
gesuchte Zahl das Produkt der beiden Anzahlen freier Paare.

Behandelt werden ein trivialer Block mit einem Block der Ordnung drei sowie
ein Vertauschungsblock mit einem Block der Ordnung drei.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {d : ℕ} (K : Plane d) (g : BasisChange d)

/-! ## Zerlegung der Quadrupelmengen -/

/-- Quadrupel mit unabhängigen Bedingungen an die ersten und die letzten beiden
Vektoren entsprechen Paaren aus zwei zulässigen Vektorpaaren. -/
private def freeQuadSplitEquiv (P Q : Vec d → Vec d → Prop) :
    {u : Vec d × Vec d × Vec d × Vec d // P u.1 u.2.1 ∧ Q u.2.2.1 u.2.2.2} ≃
      {v : Vec d × Vec d // P v.1 v.2} × {w : Vec d × Vec d // Q w.1 w.2} where
  toFun u := (⟨(u.1.1, u.1.2.1), u.2.1⟩, ⟨u.1.2.2, u.2.2⟩)
  invFun w := ⟨(w.1.1.1, w.1.1.2, w.2.1), ⟨w.1.2, w.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Produktformel bei Zerlegung in zwei Vektorpaare. -/
private theorem freeQuad_split (P Q : Vec d → Vec d → Prop) :
    quads (fun x y z w => P x y ∧ Q z w) = pairs P * pairs Q := by
  change Nat.card {u : Vec d × Vec d × Vec d × Vec d //
      P u.1 u.2.1 ∧ Q u.2.2.1 u.2.2.2} =
    Nat.card {v : Vec d × Vec d // P v.1 v.2} *
      Nat.card {w : Vec d × Vec d // Q w.1 w.2}
  exact (Nat.card_congr (freeQuadSplitEquiv P Q)).trans (Nat.card_prod _ _)

/-- Produktformel mit vorangestellten Freiheitsbedingungen: `A` und `C` sind die
Freiheitsbedingungen, `B₁`, `B₂` beschreiben die Wirkung auf dem ersten und
`D₁`, `D₂` die Wirkung auf dem zweiten Paar. -/
private theorem freeQuad_split_six (A B₁ B₂ C D₁ D₂ : Vec d → Vec d → Prop) :
    quads (fun x y z w =>
        (A x y ∧ C z w) ∧ B₁ x y ∧ B₂ x y ∧ D₁ z w ∧ D₂ z w) =
      pairs (fun x y => A x y ∧ B₁ x y ∧ B₂ x y) *
        pairs (fun z w => C z w ∧ D₁ z w ∧ D₂ z w) := by
  -- Umordnen, damit die Bedingungen an die beiden Paare getrennt stehen.
  have h : (fun x y z w : Vec d =>
        (A x y ∧ C z w) ∧ B₁ x y ∧ B₂ x y ∧ D₁ z w ∧ D₂ z w) =
      (fun x y z w : Vec d =>
        (A x y ∧ B₁ x y ∧ B₂ x y) ∧ (C z w ∧ D₁ z w ∧ D₂ z w)) := by
    funext x y z w
    exact propext
      ⟨fun h => ⟨⟨h.1.1, h.2.1, h.2.2.1⟩, h.1.2, h.2.2.2.1, h.2.2.2.2⟩,
        fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2.1, h.1.2.2, h.2.2.1, h.2.2.2⟩⟩
  exact (congrArg quads h).trans
    (freeQuad_split (fun x y => A x y ∧ B₁ x y ∧ B₂ x y)
      (fun z w => C z w ∧ D₁ z w ∧ D₂ z w))

/-! ## Zählformeln -/

/-- Freie Quadrupel aus zwei Fixvektoren und einem Block der Ordnung drei. -/
theorem free_quads_12 (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K) :
    quads (fun x y z w =>
        ((x ∉ K ∧ y ∉ K ∧ x + y ∉ K) ∧ (z ∉ K ∧ w ∉ K ∧ z + w ∉ K)) ∧
          (g x = x ∧ g y = y ∧ g z = w ∧ g w = z + w)) =
      (let n := singles (fun x => g x = x)
       let m := singles (fun x => g x = x ∧ x ∈ K)
       (n - m) * (n - 2 * m)) *
        (solutions g [true, true] -
          singles (fun x => g (g x) = x + g x ∧ x ∈ K)) := by
  -- Zuerst wird in die beiden Blöcke zerlegt.
  have h : quads (fun x y z w =>
        ((x ∉ K ∧ y ∉ K ∧ x + y ∉ K) ∧ (z ∉ K ∧ w ∉ K ∧ z + w ∉ K)) ∧
          (g x = x ∧ g y = y ∧ g z = w ∧ g w = z + w)) =
      pairs (fun x y => (x ∉ K ∧ y ∉ K ∧ x + y ∉ K) ∧ g x = x ∧ g y = y) *
        pairs (fun z w =>
          (z ∉ K ∧ w ∉ K ∧ z + w ∉ K) ∧ g z = w ∧ g w = z + w) :=
    freeQuad_split_six (fun x y => x ∉ K ∧ y ∉ K ∧ x + y ∉ K)
      (fun x _ => g x = x) (fun _ y => g y = y)
      (fun z w => z ∉ K ∧ w ∉ K ∧ z + w ∉ K)
      (fun z w => g z = w) (fun z w => g w = z + w)
  -- Danach werden die beiden Paarzahlen eingesetzt.
  rw [h, free_pairs_id K g, free_pairs_cycle K g hp]

/-- Freie Quadrupel aus einem vertauschten Paar und einem Block der
Ordnung drei. -/
theorem free_quads_mixed (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K) :
    quads (fun x y z w =>
        ((x ∉ K ∧ y ∉ K ∧ x + y ∉ K) ∧ (z ∉ K ∧ w ∉ K ∧ z + w ∉ K)) ∧
          (g x = y ∧ g y = x ∧ g z = w ∧ g w = z + w)) =
      (solutions g [true, false] -
          singles (fun x => g (g x) = x ∧ x + g x ∈ K)) *
        (solutions g [true, true] -
          singles (fun x => g (g x) = x + g x ∧ x ∈ K)) := by
  -- Zuerst wird in die beiden Blöcke zerlegt.
  have h : quads (fun x y z w =>
        ((x ∉ K ∧ y ∉ K ∧ x + y ∉ K) ∧ (z ∉ K ∧ w ∉ K ∧ z + w ∉ K)) ∧
          (g x = y ∧ g y = x ∧ g z = w ∧ g w = z + w)) =
      pairs (fun x y => (x ∉ K ∧ y ∉ K ∧ x + y ∉ K) ∧ g x = y ∧ g y = x) *
        pairs (fun z w =>
          (z ∉ K ∧ w ∉ K ∧ z + w ∉ K) ∧ g z = w ∧ g w = z + w) :=
    freeQuad_split_six (fun x y => x ∉ K ∧ y ∉ K ∧ x + y ∉ K)
      (fun x y => g x = y) (fun x y => g y = x)
      (fun z w => z ∉ K ∧ w ∉ K ∧ z + w ∉ K)
      (fun z w => g z = w) (fun z w => g w = z + w)
  -- Danach werden die beiden Paarzahlen eingesetzt.
  rw [h, free_pairs_swap K g hp, free_pairs_cycle K g hp]

end Gruppen2048.Binary.Space
