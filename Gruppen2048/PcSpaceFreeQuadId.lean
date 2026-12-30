module

public import Gruppen2048.PcSpaceFreeTripleId
public import Gruppen2048.PcSpaceSystems4

/-!
# Freie Quadrupel zum trivialen Block

Gezählt werden die Quadrupel `(x, y, z, w)` von Fixvektoren eines Basiswechsels
`g`, deren fünfzehn nichtleere Summen alle außerhalb des verbotenen Raums `K`
liegen. Ist `a` die Zahl aller Fixvektoren und `b` die Zahl der Fixvektoren in
`K`, so gibt es genau `(a - b) * (a - 2 * b) * (a - 4 * b) * (a - 8 * b)` davon.

Der Beweis beruht auf einem Verdopplungsschritt: Ist `S` eine unter Addition
abgeschlossene Bedingung und `z` ein Fixvektor außerhalb von `S`, so sind `S`
und die um `z` verschobene Bedingung disjunkt und gleich groß. Ihre Vereinigung
ist wieder unter Addition abgeschlossen. Dreimalige Anwendung auf `K` mit
`x`, `y`, `z` liefert die acht verbotenen Nebenklassen für `w`.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {d : ℕ} (K : Plane d) (g : BasisChange d)

/-! ## Faserweise Zählung -/

open Classical in
/-- Tripel werden faserweise über der ersten Komponente gezählt. -/
private theorem freeQuadId_triples_sum (P : Vec d → Vec d → Vec d → Prop) :
    triples P = ∑ x : Vec d, pairs (P x) := by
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
private theorem freeQuadId_quads_sum (P : Vec d → Vec d → Vec d → Vec d → Prop) :
    quads P = ∑ x : Vec d, triples (P x) := by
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

/-- Tripel mit konstanter Fasergröße über den Paaren mit `Q`. -/
private theorem freeQuadId_triples_of_const (P : Vec d → Vec d → Vec d → Prop)
    (Q : Vec d → Vec d → Prop) (c : ℕ)
    (hpos : ∀ x y, Q x y → singles (P x y) = c)
    (hneg : ∀ x y, ¬ Q x y → ∀ z, ¬ P x y z) :
    triples P = pairs Q * c := by
  rw [freeQuadId_triples_sum P, freePair_pairs_sum Q, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  exact freePair_pairs_of_const (P x) (Q x) c (hpos x) (hneg x)

/-- Quadrupel mit konstanter Fasergröße über den Tripeln mit `Q`. -/
private theorem freeQuadId_quads_of_const
    (P : Vec d → Vec d → Vec d → Vec d → Prop)
    (Q : Vec d → Vec d → Vec d → Prop) (c : ℕ)
    (hpos : ∀ x y z, Q x y z → singles (P x y z) = c)
    (hneg : ∀ x y z, ¬ Q x y z → ∀ w, ¬ P x y z w) :
    quads P = triples Q * c := by
  rw [freeQuadId_quads_sum P, freeQuadId_triples_sum Q, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  exact freeQuadId_triples_of_const (P x) (Q x) c (hpos x) (hneg x)

/-! ## Rechnen in Charakteristik zwei -/

/-- Über dem Körper mit zwei Elementen ist jeder Vektor zu sich selbst invers. -/
private theorem freeQuadId_add_self (z : Vec d) : z + z = 0 := by
  have h2 : (1 + 1 : F) = 0 := by
    decide
  calc
    z + z = (1 + 1 : F) • z := by rw [add_smul, one_smul]
    _ = 0 := by rw [h2, zero_smul]


/-! ## Der Verdopplungsschritt -/

/-- Die Bedingung `S` zusammen mit ihrer Verschiebung um `z`. -/
private def freeQuadId_extend (S : Vec d → Prop) (z w : Vec d) : Prop :=
  S w ∨ S (z + w)

/-- Die Erweiterung bleibt unter Addition abgeschlossen. -/
private theorem freeQuadId_extend_add (S : Vec d → Prop)
    (hS : ∀ u v, S u → S v → S (u + v)) (z : Vec d) :
    ∀ u v, freeQuadId_extend S z u → freeQuadId_extend S z v →
      freeQuadId_extend S z (u + v) := by
  intro u v hu hv
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact Or.inl (hS u v hu hv)
  · refine Or.inr ?_
    have h := hS u (z + v) hu hv
    rwa [add_left_comm] at h
  · refine Or.inr ?_
    have h := hS (z + u) v hu hv
    rwa [add_assoc] at h
  · refine Or.inl ?_
    have h := hS (z + u) (z + v) hu hv
    rwa [add_add_add_comm, freeQuadId_add_self z, zero_add] at h

/-- Verschiebung um einen Fixvektor erhält die Zahl der Fixvektoren mit `S`. -/
private theorem freeQuadId_translate (S : Vec d → Prop) {z : Vec d}
    (hg : g z = z) :
    singles (fun w => g w = w ∧ S (z + w)) =
      singles (fun w => g w = w ∧ S w) := by
  unfold singles
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.addLeft z) ?_)
  intro w
  change (g w = w ∧ S (z + w)) ↔ (g (z + w) = z + w ∧ S (z + w))
  have hadd : g (z + w) = g z + g w := map_add g z w
  constructor
  · rintro ⟨hw, hs⟩
    refine ⟨?_, hs⟩
    rw [hadd, hg, hw]
  · rintro ⟨hw, hs⟩
    refine ⟨?_, hs⟩
    rw [hadd, hg] at hw
    exact add_left_cancel hw

/-- Die Erweiterung um einen Fixvektor außerhalb von `S` verdoppelt die Anzahl. -/
private theorem freeQuadId_double (S : Vec d → Prop)
    (hS : ∀ u v, S u → S v → S (u + v)) {z : Vec d}
    (hg : g z = z) (hz : ¬ S z) :
    singles (fun w => g w = w ∧ freeQuadId_extend S z w) =
      2 * singles (fun w => g w = w ∧ S w) := by
  -- Beide Teile sind disjunkt, sonst läge `z` selbst in `S`.
  have hdisj : ∀ w : Vec d, S (z + w) → ¬ S w := by
    intro w hzw hw
    have h := hS (z + w) w hzw hw
    rw [add_assoc, freeQuadId_add_self w, add_zero] at h
    exact hz h
  have h₁ : singles (fun w => g w = w ∧ freeQuadId_extend S z w) =
      singles (fun w => (g w = w ∧ freeQuadId_extend S z w) ∧ S w) +
        singles (fun w => (g w = w ∧ freeQuadId_extend S z w) ∧ ¬ S w) :=
    freePair_singles_split (fun w => g w = w ∧ freeQuadId_extend S z w)
      (fun w => S w)
  have h₂ : singles (fun w => (g w = w ∧ freeQuadId_extend S z w) ∧ S w) =
      singles (fun w => g w = w ∧ S w) :=
    freePair_singles_congr (fun w =>
      ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Or.inl h.2⟩, h.2⟩⟩)
  have h₃ : singles (fun w => (g w = w ∧ freeQuadId_extend S z w) ∧ ¬ S w) =
      singles (fun w => g w = w ∧ S (z + w)) :=
    freePair_singles_congr (fun w =>
      ⟨fun h => ⟨h.1.1, Or.resolve_left h.1.2 h.2⟩,
        fun h => ⟨⟨h.1, Or.inr h.2⟩, hdisj w h.2⟩⟩)
  have h₄ : singles (fun w => g w = w ∧ S (z + w)) =
      singles (fun w => g w = w ∧ S w) :=
    freeQuadId_translate g S hg
  omega

/-- Drei Verdopplungen hintereinander ergeben den Faktor acht. -/
private theorem freeQuadId_double_three (S : Vec d → Prop)
    (hS : ∀ u v, S u → S v → S (u + v)) {x y z : Vec d}
    (hgx : g x = x) (hgy : g y = y) (hgz : g z = z)
    (hx : ¬ S x) (hy : ¬ freeQuadId_extend S x y)
    (hz : ¬ freeQuadId_extend (freeQuadId_extend S x) y z) :
    singles (fun w => g w = w ∧
        freeQuadId_extend (freeQuadId_extend (freeQuadId_extend S x) y) z w) =
      8 * singles (fun w => g w = w ∧ S w) := by
  have hS₁ := freeQuadId_extend_add S hS x
  have hS₂ := freeQuadId_extend_add (freeQuadId_extend S x) hS₁ y
  have h₁ := freeQuadId_double g S hS hgx hx
  have h₂ := freeQuadId_double g (freeQuadId_extend S x) hS₁ hgy hy
  have h₃ := freeQuadId_double g
    (freeQuadId_extend (freeQuadId_extend S x) y) hS₂ hgz hz
  omega

/-! ## Die Faser über einem freien Tripel -/

/-- Die acht Bedingungen an `w` als Verneinung der dreifachen Erweiterung. -/
private theorem freeQuadId_not_extend_iff (x y z w : Vec d) :
    ¬ freeQuadId_extend (freeQuadId_extend
        (freeQuadId_extend (fun v => v ∈ K) x) y) z w ↔
      (w ∉ K ∧ x + w ∉ K ∧ y + w ∉ K ∧ x + y + w ∉ K ∧
        z + w ∉ K ∧ x + z + w ∉ K ∧ y + z + w ∉ K ∧ x + y + z + w ∉ K) := by
  simp only [freeQuadId_extend, not_or, and_assoc, add_assoc]

/-- Zu einem freien Tripel von Fixvektoren zerfallen die Fixvektoren in die
zulässigen und in acht gleich große verbotene Mengen. -/
private theorem freeQuadId_fiber_card {x y z : Vec d}
    (hgx : g x = x) (hgy : g y = y) (hgz : g z = z) (h : FreeTriple K x y z) :
    singles (fun w => g w = w ∧
        (w ∉ K ∧ x + w ∉ K ∧ y + w ∉ K ∧ x + y + w ∉ K ∧
          z + w ∉ K ∧ x + z + w ∉ K ∧ y + z + w ∉ K ∧ x + y + z + w ∉ K)) +
        8 * singles (fun w => g w = w ∧ w ∈ K) =
      singles (fun w => g w = w) := by
  have hK : ∀ u v : Vec d, u ∈ K → v ∈ K → u + v ∈ K :=
    fun _ _ hu hv => K.add_mem hu hv
  have hy : ¬ freeQuadId_extend (fun v => v ∈ K) x y := by
    simp only [freeQuadId_extend, not_or]
    exact ⟨h.1.2.1, h.1.2.2⟩
  have hz : ¬ freeQuadId_extend (freeQuadId_extend (fun v => v ∈ K) x) y z := by
    simp only [freeQuadId_extend, not_or, ← add_assoc]
    exact ⟨⟨h.2.1, h.2.2.1⟩, h.2.2.2.1, h.2.2.2.2⟩
  -- Die verbotene Menge ist achtmal so groß wie die Fixmenge in `K`.
  have hcount : singles (fun w => g w = w ∧
        freeQuadId_extend (freeQuadId_extend
          (freeQuadId_extend (fun v => v ∈ K) x) y) z w) =
      8 * singles (fun w => g w = w ∧ w ∈ K) :=
    freeQuadId_double_three g (fun v => v ∈ K) hK hgx hgy hgz h.1.1 hy hz
  -- Zerlegung aller Fixvektoren in verbotene und zulässige.
  have hsplit : singles (fun w => g w = w) =
      singles (fun w => g w = w ∧
        freeQuadId_extend (freeQuadId_extend
          (freeQuadId_extend (fun v => v ∈ K) x) y) z w) +
      singles (fun w => g w = w ∧
        ¬ freeQuadId_extend (freeQuadId_extend
          (freeQuadId_extend (fun v => v ∈ K) x) y) z w) :=
    freePair_singles_split (fun w => g w = w)
      (freeQuadId_extend (freeQuadId_extend
        (freeQuadId_extend (fun v => v ∈ K) x) y) z)
  have hfree : singles (fun w => g w = w ∧
        ¬ freeQuadId_extend (freeQuadId_extend
          (freeQuadId_extend (fun v => v ∈ K) x) y) z w) =
      singles (fun w => g w = w ∧
        (w ∉ K ∧ x + w ∉ K ∧ y + w ∉ K ∧ x + y + w ∉ K ∧
          z + w ∉ K ∧ x + z + w ∉ K ∧ y + z + w ∉ K ∧ x + y + z + w ∉ K)) :=
    freePair_singles_congr (fun w =>
      ⟨fun k => ⟨k.1, (freeQuadId_not_extend_iff K x y z w).1 k.2⟩,
        fun k => ⟨k.1, (freeQuadId_not_extend_iff K x y z w).2 k.2⟩⟩)
  omega


/-! ## Die Zahl der freien Quadrupel -/

/-- Zahl der Quadrupel von Fixvektoren, deren Erzeugnis `K` nur in null trifft. -/
theorem free_quads_id (K : Plane d) (g : BasisChange d) :
    quads (fun x y z w => (FreeTriple K x y z ∧ w ∉ K ∧ x + w ∉ K ∧ y + w ∉ K ∧ x + y + w ∉ K ∧ z + w ∉ K ∧ x + z + w ∉ K ∧ y + z + w ∉ K ∧ x + y + z + w ∉ K) ∧ g x = x ∧ g y = y ∧ g z = z ∧ g w = w) =
    let a := solutions g [true]
    let b := singles (fun x => g x = x ∧ x ∈ K)
    (a-b) * (a-2*b) * (a-4*b) * (a-8*b) := by
  have hmain :
      quads (fun x y z w => (FreeTriple K x y z ∧ w ∉ K ∧ x + w ∉ K ∧ y + w ∉ K ∧ x + y + w ∉ K ∧ z + w ∉ K ∧ x + z + w ∉ K ∧ y + z + w ∉ K ∧ x + y + z + w ∉ K) ∧ g x = x ∧ g y = y ∧ g z = z ∧ g w = w) =
        triples (fun x y z => FreeTriple K x y z ∧ g x = x ∧ g y = y ∧ g z = z) *
          (singles (fun x => g x = x) -
            8 * singles (fun x => g x = x ∧ x ∈ K)) := by
    refine freeQuadId_quads_of_const _ _ _ ?_ ?_
    · -- Über jedem freien Tripel hat die Faser dieselbe Größe.
      intro x y z h
      have hf := freeQuadId_fiber_card K g h.2.1 h.2.2.1 h.2.2.2 h.1
      have he : singles (fun w => (FreeTriple K x y z ∧ w ∉ K ∧ x + w ∉ K ∧
            y + w ∉ K ∧ x + y + w ∉ K ∧ z + w ∉ K ∧ x + z + w ∉ K ∧
            y + z + w ∉ K ∧ x + y + z + w ∉ K) ∧
            g x = x ∧ g y = y ∧ g z = z ∧ g w = w) =
          singles (fun w => g w = w ∧
            (w ∉ K ∧ x + w ∉ K ∧ y + w ∉ K ∧ x + y + w ∉ K ∧
              z + w ∉ K ∧ x + z + w ∉ K ∧ y + z + w ∉ K ∧
              x + y + z + w ∉ K)) :=
        freePair_singles_congr (fun w =>
          ⟨fun k => ⟨k.2.2.2.2, k.1.2⟩,
            fun k => ⟨⟨h.1, k.2⟩, h.2.1, h.2.2.1, h.2.2.2, k.1⟩⟩)
      have hc : singles (fun w => g w = w ∧
            (w ∉ K ∧ x + w ∉ K ∧ y + w ∉ K ∧ x + y + w ∉ K ∧
              z + w ∉ K ∧ x + z + w ∉ K ∧ y + z + w ∉ K ∧
              x + y + z + w ∉ K)) =
          singles (fun x => g x = x) -
            8 * singles (fun x => g x = x ∧ x ∈ K) := by
        omega
      exact he.trans hc
    · -- Über allen anderen Tripeln ist die Faser leer.
      intro x y z h w k
      exact h ⟨k.1.1, k.2.1, k.2.2.1, k.2.2.2.1⟩
  -- Die Zahl der freien Tripel ist bereits bekannt.
  have htriples :
      triples (fun x y z => FreeTriple K x y z ∧ g x = x ∧ g y = y ∧ g z = z) =
        (singles (fun x => g x = x) - singles (fun x => g x = x ∧ x ∈ K)) *
          (singles (fun x => g x = x) -
            2 * singles (fun x => g x = x ∧ x ∈ K)) *
          (singles (fun x => g x = x) -
            4 * singles (fun x => g x = x ∧ x ∈ K)) :=
    free_triples_id K g
  rw [htriples, singles_id g] at hmain
  exact hmain

end Gruppen2048.Binary.Space
