module

public import Gruppen2048.PcSpaceFreeTripleSwap
public import Gruppen2048.PcSpaceSystems4
public import Gruppen2048.PcSpaceFreeQuadSeven

/-!
# Freie Quadrupel zum Vertauschungsblock mit zwei Fixvektoren

Gezählt werden die Quadrupel `(x, y, z, w)`, bei denen ein Basiswechsel `g`
die Vektoren `x` und `y` vertauscht und `z` sowie `w` festhält. Dabei ist
`(x, y, z)` ein freies Tripel modulo `K`, und `w` meidet die vier Nebenklassen
von `K` zu den Vektoren `0`, `x + y`, `z` und `x + y + z`.

Die Vektoren `x + y` und `z` sind Fixvektoren von `g` und unabhängig modulo `K`.
Daher sind für `w` vier paarweise disjunkte, gleich große Mengen von
Fixvektoren verboten, und die Zahl der zulässigen `w` hängt nicht vom
gewählten Tripel ab.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {d : ℕ} (K : Plane d) (g : BasisChange d)

/-! ## Disjunktheit der verbotenen Nebenklassen -/

/-- Über dem Körper mit zwei Elementen ist jeder Vektor zu sich selbst invers. -/
private theorem freeQuadSwap_add_self (v : Vec d) : v + v = 0 := by
  have h2 : (1 + 1 : F) = 0 := by
    decide
  calc
    v + v = (1 + 1 : F) • v := by rw [add_smul, one_smul]
    _ = 0 := by rw [h2, zero_smul]

/-- Liegt `a` nicht in `K`, wohl aber `a + w`, so liegt `w` nicht in `K`. -/
private theorem freeQuadSwap_notMem_of_translate {a w : Vec d}
    (ha : a ∉ K) (haw : a + w ∈ K) : w ∉ K := by
  intro hw
  have h := K.sub_mem haw hw
  rw [add_sub_cancel_right] at h
  exact ha h

/-- Liegt `a + b` nicht in `K`, so können `a + w` und `b + w` nicht beide in `K`
liegen. -/
private theorem freeQuadSwap_translates_disjoint {a b w : Vec d}
    (hab : a + b ∉ K) (haw : a + w ∈ K) : b + w ∉ K := by
  intro hbw
  have h := K.add_mem haw hbw
  have he : a + w + (b + w) = a + b := by
    rw [add_add_add_comm, freeQuadSwap_add_self, add_zero]
  rw [he] at h
  exact hab h

/-! ## Die Faser über zwei unabhängigen Fixvektoren -/

/-- Zu zwei modulo `K` unabhängigen Fixvektoren `a` und `b` zerfallen die
Fixvektoren in die zulässigen und in vier gleich große verbotene Mengen. -/
private theorem freeQuadSwap_fiber_card {a b : Vec d}
    (hga : g a = a) (hgb : g b = b) (ha : a ∉ K) (hb : b ∉ K) (hab : a + b ∉ K) :
    singles (fun w => g w = w ∧ w ∉ K ∧ a + w ∉ K ∧ b + w ∉ K ∧ a + b + w ∉ K) +
        4 * singles (fun w => g w = w ∧ w ∈ K) =
      singles (fun w => g w = w) := by
  -- Auch die Summe `a + b` ist ein Fixvektor.
  have hgab : g (a + b) = a + b := by
    have hadd : g (a + b) = g a + g b := map_add g a b
    rw [hadd, hga, hgb]
  -- Die vierte verbotene Menge ist zu den drei anderen disjunkt.
  have hsumW : ∀ w : Vec d, a + b + w ∈ K → w ∉ K := by
    intro w h
    exact freeQuadSwap_notMem_of_translate K hab h
  have hsumA : ∀ w : Vec d, a + b + w ∈ K → a + w ∉ K := by
    intro w h
    have he : a + b + w = b + (a + w) := by
      rw [add_comm a b, add_assoc]
    rw [he] at h
    exact freeQuadSwap_notMem_of_translate K hb h
  have hsumB : ∀ w : Vec d, a + b + w ∈ K → b + w ∉ K := by
    intro w h
    have he : a + b + w = a + (b + w) := add_assoc a b w
    rw [he] at h
    exact freeQuadSwap_notMem_of_translate K ha h
  -- Die ersten beiden verbotenen Mengen sind bereits für Paare gezählt.
  have h₁ : singles (fun w => g w = w ∧ w ∉ K ∧ a + w ∉ K) +
        2 * singles (fun w => g w = w ∧ w ∈ K) =
      singles (fun w => g w = w) :=
    freePair_fiber_card K g hga ha
  -- Der Rest wird nach `b + w ∈ K` zerlegt.
  have h₂ : singles (fun w => g w = w ∧ w ∉ K ∧ a + w ∉ K) =
      singles (fun w => (g w = w ∧ w ∉ K ∧ a + w ∉ K) ∧ b + w ∈ K) +
        singles (fun w => (g w = w ∧ w ∉ K ∧ a + w ∉ K) ∧ b + w ∉ K) :=
    freePair_singles_split (fun w => g w = w ∧ w ∉ K ∧ a + w ∉ K)
      (fun w => b + w ∈ K)
  -- Zuletzt wird nach `a + b + w ∈ K` zerlegt.
  have h₃ : singles (fun w => (g w = w ∧ w ∉ K ∧ a + w ∉ K) ∧ b + w ∉ K) =
      singles (fun w =>
          ((g w = w ∧ w ∉ K ∧ a + w ∉ K) ∧ b + w ∉ K) ∧ a + b + w ∈ K) +
        singles (fun w =>
          ((g w = w ∧ w ∉ K ∧ a + w ∉ K) ∧ b + w ∉ K) ∧ a + b + w ∉ K) :=
    freePair_singles_split
      (fun w => (g w = w ∧ w ∉ K ∧ a + w ∉ K) ∧ b + w ∉ K)
      (fun w => a + b + w ∈ K)
  -- Wegen der Disjunktheit entfallen die zusätzlichen Bedingungen.
  have h₄ : singles (fun w => (g w = w ∧ w ∉ K ∧ a + w ∉ K) ∧ b + w ∈ K) =
      singles (fun w => g w = w ∧ b + w ∈ K) :=
    freePair_singles_congr (fun w =>
      ⟨fun h => ⟨h.1.1, h.2⟩,
        fun h => ⟨⟨h.1, freeQuadSwap_notMem_of_translate K hb h.2,
          fun haw => freeQuadSwap_translates_disjoint K hab haw h.2⟩, h.2⟩⟩)
  have h₅ : singles (fun w =>
        ((g w = w ∧ w ∉ K ∧ a + w ∉ K) ∧ b + w ∉ K) ∧ a + b + w ∈ K) =
      singles (fun w => g w = w ∧ a + b + w ∈ K) :=
    freePair_singles_congr (fun w =>
      ⟨fun h => ⟨h.1.1.1, h.2⟩,
        fun h => ⟨⟨⟨h.1, hsumW w h.2, hsumA w h.2⟩, hsumB w h.2⟩, h.2⟩⟩)
  have h₆ : singles (fun w =>
        ((g w = w ∧ w ∉ K ∧ a + w ∉ K) ∧ b + w ∉ K) ∧ a + b + w ∉ K) =
      singles (fun w =>
        g w = w ∧ w ∉ K ∧ a + w ∉ K ∧ b + w ∉ K ∧ a + b + w ∉ K) :=
    freePair_singles_congr (fun w =>
      ⟨fun h => ⟨h.1.1.1, h.1.1.2.1, h.1.1.2.2, h.1.2, h.2⟩,
        fun h => ⟨⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2⟩⟩)
  -- Verschiebungen um Fixvektoren erhalten die Anzahl.
  have h₇ : singles (fun w => g w = w ∧ b + w ∈ K) =
      singles (fun w => g w = w ∧ w ∈ K) :=
    freePair_singles_translate K g hgb
  have h₈ : singles (fun w => g w = w ∧ a + b + w ∈ K) =
      singles (fun w => g w = w ∧ w ∈ K) :=
    freePair_singles_translate K g hgab
  omega

/-! ## Die Zählformel -/

/-- Die Zahl der Quadrupel aus einem vertauschten Paar und zwei Fixvektoren:
Die Zahl der freien Tripel `(x, y, z)` wird mit der Zahl der Fixvektoren `w`
multipliziert, die zu einem solchen Tripel zulässig sind. -/
theorem free_quads_swap (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K) :
    quads (fun x y z w => (FreeTriple K x y z ∧ w ∉ K ∧ x + y + w ∉ K ∧ z + w ∉ K ∧ x + y + z + w ∉ K) ∧ g x = y ∧ g y = x ∧ g z = z ∧ g w = w) =
    ((solutions g [true,false] - singles (fun x => g (g x) = x ∧ x + g x ∈ K)) * (singles (fun x => g x = x) - 2*singles (fun x => g x = x ∧ x ∈ K))) *
    (singles (fun x => g x = x) - 4*singles (fun x => g x = x ∧ x ∈ K)) := by
  have hmain :
      quads (fun x y z w => (FreeTriple K x y z ∧ w ∉ K ∧ x + y + w ∉ K ∧
          z + w ∉ K ∧ x + y + z + w ∉ K) ∧
          g x = y ∧ g y = x ∧ g z = z ∧ g w = w) =
        triples (fun x y z => FreeTriple K x y z ∧ g x = y ∧ g y = x ∧ g z = z) *
          (singles (fun x => g x = x) -
            4*singles (fun x => g x = x ∧ x ∈ K)) := by
    refine freeQuad_fibers _ _ _ ?_ ?_
    · -- Über jedem freien Tripel hat die Faser dieselbe Größe.
      intro x y z h
      -- Die Summe `x + y` ist ein Fixvektor.
      have hfix : g (x + y) = x + y := by
        have hadd : g (x + y) = g x + g y := map_add g x y
        rw [hadd, h.2.1, h.2.2.1]
        exact add_comm y x
      have hf := freeQuadSwap_fiber_card K g hfix h.2.2.2
        h.1.1.2.2 h.1.2.1 h.1.2.2.2.2
      have he : singles (fun w => (FreeTriple K x y z ∧ w ∉ K ∧ x + y + w ∉ K ∧
            z + w ∉ K ∧ x + y + z + w ∉ K) ∧
            g x = y ∧ g y = x ∧ g z = z ∧ g w = w) =
          singles (fun w => g w = w ∧ w ∉ K ∧ x + y + w ∉ K ∧
            z + w ∉ K ∧ x + y + z + w ∉ K) :=
        freePair_singles_congr (fun w =>
          ⟨fun k => ⟨k.2.2.2.2, k.1.2⟩,
            fun k => ⟨⟨h.1, k.2⟩, h.2.1, h.2.2.1, h.2.2.2, k.1⟩⟩)
      have hc : singles (fun w => g w = w ∧ w ∉ K ∧ x + y + w ∉ K ∧
            z + w ∉ K ∧ x + y + z + w ∉ K) =
          singles (fun x => g x = x) -
            4*singles (fun x => g x = x ∧ x ∈ K) :=
        Nat.eq_sub_of_add_eq hf
      exact he.trans hc
    · -- Über allen anderen Tripeln ist die Faser leer.
      intro x y z h w k
      exact h ⟨k.1.1, k.2.1, k.2.2.1, k.2.2.2.1⟩
  -- Die Zahl der freien Tripel ist bereits bekannt.
  rw [free_triples_swap K g hp] at hmain
  exact hmain

end Gruppen2048.Binary.Space
