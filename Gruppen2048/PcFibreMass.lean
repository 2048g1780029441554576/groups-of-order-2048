module

public import Gruppen2048.Census
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.SetTheory.Cardinal.Finite

/-!
Massenformel für Fasern: eine Fassung des Lemmas von Burnside ohne Gruppenstruktur.

Statt Summen zu vertauschen, wird eine explizite Bijektion angegeben. Ist `r` ein
Rechtsinverses von `f` und `τ x` eine Permutation mit `A i x = A (τ x i) (r (f x))`,
so ist `(i, x) ↦ (f x, τ x i)` eine Bijektion von den Paaren mit `A i x = x`
auf `Y × I`. Die Hilfsaussagen stehen in `Gruppen2048.PcFibreMass`, die
Hauptsätze in `Gruppen2048.PC`.
-/
@[expose] public section

namespace Gruppen2048.PcFibreMass

/-- Die Mächtigkeit einer endlichen disjunkten Vereinigung ist die Summe der Mächtigkeiten. -/
theorem card_sigma_eq_sum {I : Type} [Fintype I] (P : I → Type) [∀ i, Finite (P i)] :
    Nat.card (Sigma P) = ∑ i : I, Nat.card (P i) := by
  let : ∀ i, Fintype (P i) := fun i => Fintype.ofFinite (P i)
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]

/-- Ordnet einem Fixpunktpaar `(i, x)` das Paar `(f x, τ x i)` zu. -/
def toPair {X Y I : Type} (f : X → Y) (A : I → X → X) (τ : X → Equiv.Perm I) :
    (Σ i : I, {x : X // A i x = x}) → Y × I :=
  fun p => (f p.2.1, τ p.2.1 p.1)

/-- Die Zuordnung `toPair` ist bijektiv. Endlichkeit wird hier nicht benötigt. -/
theorem toPair_bijective {X Y I : Type} (f : X → Y) (r : Y → X)
    (hr : ∀ y, f (r y) = y) (A : I → X → X) (ha : ∀ i x, f (A i x) = f x)
    (τ : X → Equiv.Perm I) (hτ : ∀ x i, A i x = A (τ x i) (r (f x))) :
    Function.Bijective (toPair f A τ) := by
  constructor
  · -- Injektivität: `x` ist durch `f x` und `τ x i` bestimmt, danach auch `i`.
    rintro ⟨i, x, hx⟩ ⟨j, z, hz⟩ h
    have h1 : f x = f z := congrArg Prod.fst h
    have h2 : τ x i = τ z j := congrArg Prod.snd h
    have hxz : x = z := by
      calc
        x = A i x := hx.symm
        _ = A (τ x i) (r (f x)) := hτ x i
        _ = A (τ z j) (r (f z)) := by rw [h1, h2]
        _ = A j z := (hτ z j).symm
        _ = z := hz
    subst hxz
    have hij : i = j := (τ _).injective h2
    subst hij
    rfl
  · -- Surjektivität: das Urbild von `(y, j)` hat die zweite Komponente `A j (r y)`.
    rintro ⟨y, j⟩
    have hy : f (A j (r y)) = y := (ha j (r y)).trans (hr y)
    have hfix : A ((τ (A j (r y))).symm j) (A j (r y)) = A j (r y) := by
      rw [hτ (A j (r y)) ((τ (A j (r y))).symm j), Equiv.apply_symm_apply, hy]
    refine ⟨⟨(τ (A j (r y))).symm j, ⟨A j (r y), hfix⟩⟩, ?_⟩
    exact Prod.ext hy (Equiv.apply_symm_apply (τ (A j (r y))) j)

/-- Zählfassung der Bijektion, noch ohne Summen und ohne Endlichkeitsannahmen. -/
theorem card_fixedPairs {X Y I : Type} (f : X → Y)
    (hs : Function.Surjective f) (A : I → X → X)
    (ha : ∀ i x, f (A i x) = f x)
    (hi : ∀ x x', f x = f x' → ∃ σ : Equiv.Perm I, ∀ i, A i x = A (σ i) x') :
    Nat.card (Σ i : I, {x : X // A i x = x}) = Nat.card Y * Nat.card I := by
  -- Wahl eines Rechtsinversen von `f`.
  have hs' : ∀ y, ∃ x, f x = y := hs
  choose r hr using hs'
  -- Wahl der Permutationen, die `x` mit dem Vertreter `r (f x)` vergleichen.
  have hσ : ∀ x, ∃ σ : Equiv.Perm I, ∀ i, A i x = A (σ i) (r (f x)) :=
    fun x => hi x (r (f x)) (hr (f x)).symm
  choose τ hτ using hσ
  calc
    Nat.card (Σ i : I, {x : X // A i x = x}) = Nat.card (Y × I) :=
      Nat.card_congr (Equiv.ofBijective (toPair f A τ)
        (toPair_bijective f r hr A ha τ hτ))
    _ = Nat.card Y * Nat.card I := Nat.card_prod Y I

end Gruppen2048.PcFibreMass

namespace Gruppen2048.PC

/-- Massenformel: Die Gesamtzahl der Fixpunkte aller `A i` ist die Zahl der Fasern
von `f`, multipliziert mit der Zahl der Indizes. -/
theorem mass_of_fibres {X Y I : Type} [Finite X] [Finite Y] [Fintype I] (f : X → Y)
    (hs : Function.Surjective f) (A : I → X → X)
    (ha : ∀ i x, f (A i x) = f x)
    (hi : ∀ x x', f x = f x' → ∃ σ : Equiv.Perm I, ∀ i, A i x = A (σ i) x') :
    ∑ i : I, Nat.card {x : X // A i x = x} = Nat.card Y * Nat.card I :=
  (Gruppen2048.PcFibreMass.card_sigma_eq_sum
    (fun i : I => {x : X // A i x = x})).symm.trans
    (Gruppen2048.PcFibreMass.card_fixedPairs f hs A ha hi)

/-- Aufgelöste Fassung: Die Zahl der Klassen ist die mittlere Fixpunktzahl. -/
theorem card_eq_sum_div {X Y I : Type} [Finite X] [Finite Y] [Fintype I] [Nonempty I]
    (f : X → Y) (hs : Function.Surjective f) (A : I → X → X)
    (ha : ∀ i x, f (A i x) = f x)
    (hi : ∀ x x', f x = f x' → ∃ σ : Equiv.Perm I, ∀ i, A i x = A (σ i) x') :
    Nat.card Y = (∑ i : I, Nat.card {x : X // A i x = x}) / Nat.card I := by
  have hpos : 0 < Nat.card I := Nat.card_pos
  rw [mass_of_fibres f hs A ha hi]
  exact (Nat.mul_div_cancel (Nat.card Y) hpos).symm

end Gruppen2048.PC
