module

public import Gruppen2048.PcSpaceFreeTriple

/-!
# Freie Tripel zum Vertauschungsblock mit Fixvektor

Gezählt werden die Tripel `(x, y, z)`, deren sieben nichtleere Summen den
verbotenen Raum `K` meiden, wobei ein Basiswechsel `g` die Vektoren `x` und `y`
vertauscht und `z` festhält. Dabei sei `K` unter `g` stabil.

Zu einem freien vertauschten Paar `(x, y)` ist `x + y` ein Fixvektor außerhalb
von `K`. Für einen Fixvektor `z` liegen `x + z` und `y + z` automatisch
außerhalb von `K`: Andernfalls lägen beide in `K`, also auch ihre Summe `x + y`.
Es bleiben die Bedingungen `z ∉ K` und `(x + y) + z ∉ K`, und die Zahl
dieser `z` hängt nicht vom gewählten Paar ab.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

/-! ## Faserweise Zählung über Paaren -/

/-- Haben alle Fasern über den zulässigen Paaren dieselbe Größe `c`, so ist
die Zahl der Tripel das Produkt aus der Zahl der Paare und `c`. -/
private theorem freeTripleSwap_card_fiberwise {d : ℕ}
    (Q : Vec d → Vec d → Prop) (R : Vec d → Vec d → Vec d → Prop) (c : ℕ)
    (hc : ∀ x y, Q x y → singles (R x y) = c) :
    triples (fun x y z => Q x y ∧ R x y z) = pairs Q * c := by
  classical
  -- Ein Tripel ist ein zulässiges Paar zusammen mit einem Element der Faser.
  let e₁ : {u : Vec d × Vec d × Vec d // Q u.1 u.2.1 ∧ R u.1 u.2.1 u.2.2} ≃
      Sigma (fun v : {v : Vec d × Vec d // Q v.1 v.2} =>
        {z : Vec d // R v.1.1 v.1.2 z}) :=
    { toFun := fun u => ⟨⟨(u.1.1, u.1.2.1), u.2.1⟩, ⟨u.1.2.2, u.2.2⟩⟩
      invFun := fun w => ⟨(w.1.1.1, w.1.1.2, w.2.1), ⟨w.1.2, w.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard : ∀ v : {v : Vec d × Vec d // Q v.1 v.2},
      Fintype.card {z : Vec d // R v.1.1 v.1.2 z} = c := by
    intro v
    rw [← Nat.card_eq_fintype_card]
    exact hc v.1.1 v.1.2 v.2
  -- Jede Faser wird mit derselben Standardmenge identifiziert.
  let e₂ : ∀ v : {v : Vec d × Vec d // Q v.1 v.2},
      {z : Vec d // R v.1.1 v.1.2 z} ≃ Fin c :=
    fun v => Fintype.equivFinOfCardEq (hcard v)
  have hfin : Nat.card (Fin c) = c := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  change Nat.card {u : Vec d × Vec d × Vec d //
      Q u.1 u.2.1 ∧ R u.1 u.2.1 u.2.2} =
    Nat.card {v : Vec d × Vec d // Q v.1 v.2} * c
  calc
    Nat.card {u : Vec d × Vec d × Vec d // Q u.1 u.2.1 ∧ R u.1 u.2.1 u.2.2}
        = Nat.card ({v : Vec d × Vec d // Q v.1 v.2} × Fin c) :=
      Nat.card_congr
        (e₁.trans ((Equiv.sigmaCongrRight e₂).trans (Equiv.sigmaEquivProd _ _)))
    _ = Nat.card {v : Vec d × Vec d // Q v.1 v.2} * c := by
      rw [Nat.card_prod, hfin]

/-! ## Die Faser über einem vertauschten Paar -/

/-- In Charakteristik zwei ist jeder Vektor zu sich selbst invers. -/
private theorem freeTripleSwap_add_self {d : ℕ} (z : Vec d) : z + z = 0 := by
  have h₂ : (1 : F) + 1 = 0 := by
    decide
  have hz : z + z = ((1 : F) + 1) • z := by
    rw [add_smul, one_smul]
  rw [hz, h₂, zero_smul]

/-- Bildet `g` den Vektor `x` auf `y` ab und liegt `x + y` nicht in `K`,
so liegt auch `x + z` für keinen Fixvektor `z` in `K`. -/
private theorem freeTripleSwap_mixed_outside {d : ℕ} (K : Plane d)
    (g : BasisChange d) (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K) {x y z : Vec d}
    (hxy : x + y ∉ K) (hgx : g x = y) (hz : g z = z) :
    x + z ∉ K := by
  intro h
  have h' : g (x + z) ∈ K := (hp (x + z)).mp h
  have hadd : g (x + z) = g x + g z := map_add g x z
  rw [hadd, hgx, hz] at h'
  -- Nun liegen `x + z` und `y + z` in `K`, also auch ihre Summe `x + y`.
  have hs : (x + z) + (y + z) ∈ K := Submodule.add_mem K h h'
  have he : (x + z) + (y + z) = x + y := by
    rw [add_add_add_comm, freeTripleSwap_add_self z, add_zero]
  rw [he] at hs
  exact hxy hs

/-- Die Zahl der zulässigen Fixvektoren `z` zu einem freien vertauschten
Paar `(x, y)`. Sie hängt nicht vom Paar ab. -/
private theorem freeTripleSwap_fiber_card {d : ℕ} (K : Plane d)
    (g : BasisChange d) (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K) {x y : Vec d}
    (hxy : x + y ∉ K) (hgx : g x = y) (hgy : g y = x) :
    singles (fun z => (z ∉ K ∧ x + z ∉ K ∧ y + z ∉ K ∧ x + y + z ∉ K) ∧ g z = z) =
      singles (fun x => g x = x) - 2 * singles (fun x => g x = x ∧ x ∈ K) := by
  -- Die Summe `x + y` ist ein Fixvektor.
  have hfix : g (x + y) = x + y := by
    have hadd : g (x + y) = g x + g y := map_add g x y
    rw [hadd, hgx, hgy]
    exact add_comm y x
  have hyx : y + x ∉ K := by
    intro h
    rw [add_comm y x] at h
    exact hxy h
  -- Die gemischten Bedingungen sind für Fixvektoren automatisch erfüllt.
  have hred : singles (fun z =>
        (z ∉ K ∧ x + z ∉ K ∧ y + z ∉ K ∧ x + y + z ∉ K) ∧ g z = z) =
      singles (fun z => g z = z ∧ z ∉ K ∧ x + y + z ∉ K) :=
    freePair_singles_congr (fun z =>
      ⟨fun h => ⟨h.2, h.1.1, h.1.2.2.2⟩,
        fun h => ⟨⟨h.2.1,
          freeTripleSwap_mixed_outside K g hp hxy hgx h.1,
          freeTripleSwap_mixed_outside K g hp hyx hgy h.1,
          h.2.2⟩, h.1⟩⟩)
  have hcount : singles (fun z => g z = z ∧ z ∉ K ∧ x + y + z ∉ K) +
        2 * singles (fun x => g x = x ∧ x ∈ K) =
      singles (fun x => g x = x) :=
    freePair_fiber_card K g hfix hxy
  rw [hred]
  exact Nat.eq_sub_of_add_eq hcount

/-! ## Umordnung der Bedingungen -/

/-- Die Bedingungen an ein freies Tripel zerfallen in eine Bedingung an das
Paar `(x, y)` und eine Bedingung an `z` über diesem Paar. -/
private theorem freeTripleSwap_condition_iff {d : ℕ} (K : Plane d)
    (g : BasisChange d) (x y z : Vec d) :
    (FreeTriple K x y z ∧ g x = y ∧ g y = x ∧ g z = z) ↔
      (((x ∉ K ∧ y ∉ K ∧ x + y ∉ K) ∧ g x = y ∧ g y = x) ∧
        ((z ∉ K ∧ x + z ∉ K ∧ y + z ∉ K ∧ x + y + z ∉ K) ∧ g z = z)) := by
  unfold FreeTriple
  constructor
  · rintro ⟨⟨hpair, hthird⟩, hgx, hgy, hgz⟩
    exact ⟨⟨hpair, hgx, hgy⟩, hthird, hgz⟩
  · rintro ⟨⟨hpair, hgx, hgy⟩, hthird, hgz⟩
    exact ⟨⟨hpair, hthird⟩, hgx, hgy, hgz⟩

/-! ## Die Zählformel -/

/-- Die Zahl der freien Tripel aus einem vertauschten Paar und einem
Fixvektor: Die Zahl der freien vertauschten Paare wird mit der Zahl der
Fixvektoren multipliziert, die zu einem solchen Paar zulässig sind. -/
theorem free_triples_swap {d : ℕ} (K : Plane d) (g : BasisChange d)
    (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K) :
    triples (fun x y z => FreeTriple K x y z ∧ g x = y ∧ g y = x ∧ g z = z) =
      (solutions g [true,false] - singles (fun x => g (g x) = x ∧ x + g x ∈ K)) *
        (singles (fun x => g x = x) - 2*singles (fun x => g x = x ∧ x ∈ K)) := by
  have hcond : (fun x y z : Vec d =>
        FreeTriple K x y z ∧ g x = y ∧ g y = x ∧ g z = z) =
      (fun x y z : Vec d =>
        ((x ∉ K ∧ y ∉ K ∧ x + y ∉ K) ∧ g x = y ∧ g y = x) ∧
          ((z ∉ K ∧ x + z ∉ K ∧ y + z ∉ K ∧ x + y + z ∉ K) ∧ g z = z)) :=
    funext fun x => funext fun y => funext fun z =>
      propext (freeTripleSwap_condition_iff K g x y z)
  calc
    triples (fun x y z => FreeTriple K x y z ∧ g x = y ∧ g y = x ∧ g z = z)
        = triples (fun x y z =>
            ((x ∉ K ∧ y ∉ K ∧ x + y ∉ K) ∧ g x = y ∧ g y = x) ∧
              ((z ∉ K ∧ x + z ∉ K ∧ y + z ∉ K ∧ x + y + z ∉ K) ∧ g z = z)) :=
      congrArg triples hcond
    _ = pairs (fun x y => (x ∉ K ∧ y ∉ K ∧ x + y ∉ K) ∧ g x = y ∧ g y = x) *
          (singles (fun x => g x = x) - 2*singles (fun x => g x = x ∧ x ∈ K)) :=
      freeTripleSwap_card_fiberwise
        (fun x y => (x ∉ K ∧ y ∉ K ∧ x + y ∉ K) ∧ g x = y ∧ g y = x)
        (fun x y z =>
          (z ∉ K ∧ x + z ∉ K ∧ y + z ∉ K ∧ x + y + z ∉ K) ∧ g z = z)
        (singles (fun x => g x = x) - 2*singles (fun x => g x = x ∧ x ∈ K))
        (fun _ _ h => freeTripleSwap_fiber_card K g hp h.1.2.2 h.2.1 h.2.2)
    _ = (solutions g [true,false] -
            singles (fun x => g (g x) = x ∧ x + g x ∈ K)) *
          (singles (fun x => g x = x) - 2*singles (fun x => g x = x ∧ x ∈ K)) := by
      rw [free_pairs_swap K g hp]

end Gruppen2048.Binary.Space
