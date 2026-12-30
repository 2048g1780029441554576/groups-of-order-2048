module

public import Gruppen2048.PcSpaceFreeTriple

/-!
# Freie Tripel zum Fixvektor mit zyklischem Block

Gezählt werden die Tripel `(x, y, z)` mit `g x = x`, `g y = z` und
`g z = y + z`, deren sieben nichtleere Summen alle außerhalb des verbotenen
Raums `K` liegen. Dabei ist `K` unter dem Basiswechsel `g` stabil.

Die gemischten Summen `x + y`, `x + z` und `x + y + z` werden von `g` zyklisch
vertauscht. Läge eine davon in `K`, so lägen alle drei in `K` und damit auch
`x`. Die Bedingungen an die gemischten Summen folgen also bereits aus `x ∉ K`,
und die gesuchte Zahl ist ein Produkt aus einer Einzelzahl und einer Paarzahl.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

/-! ## Hilfsaussagen -/

/-- Gleichwertige Bedingungen werden von gleich vielen Tripeln erfüllt. -/
private theorem freeTripleCycle_triples_congr {d : ℕ}
    {P Q : Vec d → Vec d → Vec d → Prop}
    (h : ∀ x y z, P x y z ↔ Q x y z) : triples P = triples Q :=
  congrArg triples
    (funext fun x => funext fun y => funext fun z => propext (h x y z))

/-- Die Fixvektoren außerhalb von `K` bilden das Komplement der Fixvektoren
in `K`. -/
private theorem freeTripleCycle_fixed_outside {d : ℕ} (K : Plane d)
    (g : BasisChange d) :
    singles (fun x => g x = x ∧ x ∉ K) =
      singles (fun x => g x = x) - singles (fun x => g x = x ∧ x ∈ K) := by
  have hs : singles (fun x => g x = x) =
      singles (fun x => g x = x ∧ x ∈ K) + singles (fun x => g x = x ∧ x ∉ K) :=
    freePair_singles_split (fun x => g x = x) (fun x => x ∈ K)
  omega

/-- Der Basiswechsel bildet `x + y` auf `x + z` ab. -/
private theorem freeTripleCycle_image_first {d : ℕ} (g : BasisChange d)
    {x y z : Vec d} (hx : g x = x) (hy : g y = z) :
    g (x + y) = x + z := by
  have hadd : g (x + y) = g x + g y := map_add g x y
  rw [hadd, hx, hy]

/-- Der Basiswechsel bildet `x + z` auf `x + y + z` ab. -/
private theorem freeTripleCycle_image_second {d : ℕ} (g : BasisChange d)
    {x y z : Vec d} (hx : g x = x) (hz : g z = y + z) :
    g (x + z) = x + y + z := by
  have hadd : g (x + z) = g x + g z := map_add g x z
  rw [hadd, hx, hz, ← add_assoc]

/-- Liegen alle drei gemischten Summen in `K`, so liegt auch `x` in `K`. -/
private theorem freeTripleCycle_mem_of_mixed {d : ℕ} (K : Plane d)
    {x y z : Vec d} (h₁ : x + y ∈ K) (h₂ : x + z ∈ K) (h₃ : x + y + z ∈ K) :
    x ∈ K := by
  -- Die Differenz der dritten und der ersten Summe ist `z`.
  have hz := K.sub_mem h₃ h₁
  rw [add_sub_cancel_left] at hz
  -- Die Differenz der zweiten Summe und `z` ist `x`.
  have hx := K.sub_mem h₂ hz
  rw [add_sub_cancel_right] at hx
  exact hx

/-- Liegt der Fixvektor `x` außerhalb von `K`, so liegen auch alle drei
gemischten Summen außerhalb von `K`. -/
private theorem freeTripleCycle_mixed_not_mem {d : ℕ} (K : Plane d)
    (g : BasisChange d) (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K) {x y z : Vec d}
    (hx : g x = x) (hy : g y = z) (hz : g z = y + z) (hxK : x ∉ K) :
    x + y ∉ K ∧ x + z ∉ K ∧ x + y + z ∉ K := by
  -- Die drei Zugehörigkeiten sind wegen der Stabilität gleichwertig.
  have e₁ : x + y ∈ K ↔ x + z ∈ K := by
    have h := hp (x + y)
    rw [freeTripleCycle_image_first g hx hy] at h
    exact h
  have e₂ : x + z ∈ K ↔ x + y + z ∈ K := by
    have h := hp (x + z)
    rw [freeTripleCycle_image_second g hx hz] at h
    exact h
  have hxy : x + y ∉ K := fun h =>
    hxK (freeTripleCycle_mem_of_mixed K h (e₁.mp h) (e₂.mp (e₁.mp h)))
  have hxz : x + z ∉ K := fun h => hxy (e₁.mpr h)
  have hxyz : x + y + z ∉ K := fun h => hxz (e₂.mpr h)
  exact ⟨hxy, hxz, hxyz⟩

/-- Die Bedingung an das Tripel zerfällt in eine Bedingung an `x` und eine
davon unabhängige Bedingung an das Paar `(y, z)`. -/
private theorem freeTripleCycle_condition_split {d : ℕ} (K : Plane d)
    (g : BasisChange d) (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K) (x y z : Vec d) :
    (FreeTriple K x y z ∧ g x = x ∧ g y = z ∧ g z = y + z) ↔
      ((g x = x ∧ x ∉ K) ∧
        ((y ∉ K ∧ z ∉ K ∧ y + z ∉ K) ∧ g y = z ∧ g z = y + z)) := by
  constructor
  · rintro ⟨hf, hx, hy, hz⟩
    unfold FreeTriple at hf
    obtain ⟨⟨hxK, hyK, _⟩, hzK, _, hyzK, _⟩ := hf
    exact ⟨⟨hx, hxK⟩, ⟨hyK, hzK, hyzK⟩, hy, hz⟩
  · rintro ⟨⟨hx, hxK⟩, ⟨hyK, hzK, hyzK⟩, hy, hz⟩
    obtain ⟨hxy, hxz, hxyz⟩ :=
      freeTripleCycle_mixed_not_mem K g hp hx hy hz hxK
    have hf : FreeTriple K x y z := by
      unfold FreeTriple
      exact ⟨⟨hxK, hyK, hxy⟩, hzK, hxz, hyzK, hxyz⟩
    exact ⟨hf, hx, hy, hz⟩

/-! ## Zählformel -/

/-- Die Zahl der freien Tripel aus einem Fixvektor und einem zyklischen Block
ist das Produkt aus der Zahl der Fixvektoren außerhalb von `K` und der Zahl der
Lösungen der zyklischen Rekursion außerhalb von `K`. -/
theorem free_triples_cycle {d : ℕ} (K : Plane d) (g : BasisChange d)
    (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K) :
    triples (fun x y z =>
        FreeTriple K x y z ∧ g x = x ∧ g y = z ∧ g z = y + z) =
      (singles (fun x => g x = x) - singles (fun x => g x = x ∧ x ∈ K)) *
        (solutions g [true, true] -
          singles (fun x => g (g x) = x + g x ∧ x ∈ K)) := by
  calc
    triples (fun x y z =>
        FreeTriple K x y z ∧ g x = x ∧ g y = z ∧ g z = y + z)
        = triples (fun x y z => (g x = x ∧ x ∉ K) ∧
            ((y ∉ K ∧ z ∉ K ∧ y + z ∉ K) ∧ g y = z ∧ g z = y + z)) :=
      freeTripleCycle_triples_congr
        (fun x y z => freeTripleCycle_condition_split K g hp x y z)
    _ = singles (fun x => g x = x ∧ x ∉ K) *
          pairs (fun y z =>
            (y ∉ K ∧ z ∉ K ∧ y + z ∉ K) ∧ g y = z ∧ g z = y + z) :=
      triples_split_left (fun x => g x = x ∧ x ∉ K)
        (fun y z => (y ∉ K ∧ z ∉ K ∧ y + z ∉ K) ∧ g y = z ∧ g z = y + z)
    _ = (singles (fun x => g x = x) - singles (fun x => g x = x ∧ x ∈ K)) *
          (solutions g [true, true] -
            singles (fun x => g (g x) = x + g x ∧ x ∈ K)) := by
      rw [freeTripleCycle_fixed_outside K g, free_pairs_cycle K g hp]

end Gruppen2048.Binary.Space
