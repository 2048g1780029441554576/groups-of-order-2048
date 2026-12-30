module

public import Gruppen2048.PcSpaceFreeTriple

/-!
# Freie Tripel zum trivialen Block

Gezählt werden die Tripel `(x, y, z)` von Fixvektoren eines Basiswechsels `g`,
deren sieben nichtleere Summen alle außerhalb des verbotenen Raums `K` liegen.
Ist `n` die Zahl aller Fixvektoren und `m` die Zahl der Fixvektoren in `K`,
so gibt es genau `(n - m) * (n - 2 * m) * (n - 4 * m)` solche Tripel.

Zu einem festen freien Paar `(x, y)` sind für `z` vier paarweise disjunkte
Mengen verboten, nämlich `z ∈ K`, `x + z ∈ K`, `y + z ∈ K` und `x + y + z ∈ K`.
Jede von ihnen geht durch Verschiebung aus den Fixvektoren in `K` hervor.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {d : ℕ}

/-! ## Faserweise Zählung von Tripeln -/

open Classical in
/-- Tripel werden faserweise über der ersten Komponente gezählt. -/
private theorem freeTripleId_triples_sum (P : Vec d → Vec d → Vec d → Prop) :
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

/-- Haben alle Fasern über den Paaren mit `Q` dieselbe Größe `c` und sind alle
übrigen Fasern leer, so ist die Zahl der Tripel ein Produkt. -/
private theorem freeTripleId_triples_of_const (P : Vec d → Vec d → Vec d → Prop)
    (Q : Vec d → Vec d → Prop) (c : ℕ)
    (hpos : ∀ x y, Q x y → singles (P x y) = c)
    (hneg : ∀ x y, ¬ Q x y → ∀ z, ¬ P x y z) :
    triples P = pairs Q * c := by
  rw [freeTripleId_triples_sum P, freePair_pairs_sum Q, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  exact freePair_pairs_of_const (P x) (Q x) c (hpos x) (hneg x)

/-! ## Disjunktheit der verbotenen Nebenklassen -/

/-- Über dem Körper mit zwei Elementen ist jeder Vektor zu sich selbst invers. -/
private theorem freeTripleId_add_self (z : Vec d) : z + z = 0 := by
  have h2 : (1 + 1 : F) = 0 := by
    decide
  calc
    z + z = (1 + 1 : F) • z := by rw [add_smul, one_smul]
    _ = 0 := by rw [h2, zero_smul]

/-- Liegt `a` nicht in `K`, wohl aber `a + z`, so liegt `z` nicht in `K`. -/
private theorem freeTripleId_notMem_of_translate (K : Plane d) {a z : Vec d}
    (ha : a ∉ K) (haz : a + z ∈ K) : z ∉ K := by
  intro hz
  have h := K.sub_mem haz hz
  rw [add_sub_cancel_right] at h
  exact ha h

/-- Liegt `a + b` nicht in `K`, so können `a + z` und `b + z` nicht beide in `K`
liegen. -/
private theorem freeTripleId_translates_disjoint (K : Plane d) {a b z : Vec d}
    (hab : a + b ∉ K) (haz : a + z ∈ K) : b + z ∉ K := by
  intro hbz
  have h := K.add_mem haz hbz
  have he : a + z + (b + z) = a + b := by
    rw [add_add_add_comm, freeTripleId_add_self, add_zero]
  rw [he] at h
  exact hab h

/-! ## Die Faser über einem freien Paar -/

/-- Zu einem freien Paar `(x, y)` von Fixvektoren zerfallen die Fixvektoren in
die zulässigen und in vier gleich große verbotene Mengen. -/
private theorem freeTripleId_fiber_card (K : Plane d) (g : BasisChange d) {x y : Vec d}
    (hgx : g x = x) (hgy : g y = y) (hx : x ∉ K) (hy : y ∉ K) (hxy : x + y ∉ K) :
    singles (fun z => g z = z ∧ z ∉ K ∧ x + z ∉ K ∧ y + z ∉ K ∧ x + y + z ∉ K) +
        4 * singles (fun z => g z = z ∧ z ∈ K) =
      singles (fun z => g z = z) := by
  -- Auch die Summe `x + y` ist ein Fixvektor.
  have hgxy : g (x + y) = x + y := by
    have hadd : g (x + y) = g x + g y := map_add g x y
    rw [hadd, hgx, hgy]
  -- Die vierte verbotene Menge ist zu den drei anderen disjunkt.
  have hsumZ : ∀ z : Vec d, x + y + z ∈ K → z ∉ K := by
    intro z h
    exact freeTripleId_notMem_of_translate K hxy h
  have hsumX : ∀ z : Vec d, x + y + z ∈ K → x + z ∉ K := by
    intro z h
    have he : x + y + z = y + (x + z) := by
      rw [add_comm x y, add_assoc]
    rw [he] at h
    exact freeTripleId_notMem_of_translate K hy h
  have hsumY : ∀ z : Vec d, x + y + z ∈ K → y + z ∉ K := by
    intro z h
    have he : x + y + z = x + (y + z) := add_assoc x y z
    rw [he] at h
    exact freeTripleId_notMem_of_translate K hx h
  -- Die ersten beiden verbotenen Mengen sind bereits für Paare gezählt.
  have h₁ : singles (fun z => g z = z ∧ z ∉ K ∧ x + z ∉ K) +
        2 * singles (fun z => g z = z ∧ z ∈ K) =
      singles (fun z => g z = z) :=
    freePair_fiber_card K g hgx hx
  -- Der Rest wird nach `y + z ∈ K` zerlegt.
  have h₂ : singles (fun z => g z = z ∧ z ∉ K ∧ x + z ∉ K) =
      singles (fun z => (g z = z ∧ z ∉ K ∧ x + z ∉ K) ∧ y + z ∈ K) +
        singles (fun z => (g z = z ∧ z ∉ K ∧ x + z ∉ K) ∧ y + z ∉ K) :=
    freePair_singles_split (fun z => g z = z ∧ z ∉ K ∧ x + z ∉ K)
      (fun z => y + z ∈ K)
  -- Zuletzt wird nach `x + y + z ∈ K` zerlegt.
  have h₃ : singles (fun z => (g z = z ∧ z ∉ K ∧ x + z ∉ K) ∧ y + z ∉ K) =
      singles (fun z =>
          ((g z = z ∧ z ∉ K ∧ x + z ∉ K) ∧ y + z ∉ K) ∧ x + y + z ∈ K) +
        singles (fun z =>
          ((g z = z ∧ z ∉ K ∧ x + z ∉ K) ∧ y + z ∉ K) ∧ x + y + z ∉ K) :=
    freePair_singles_split
      (fun z => (g z = z ∧ z ∉ K ∧ x + z ∉ K) ∧ y + z ∉ K)
      (fun z => x + y + z ∈ K)
  -- Wegen der Disjunktheit entfallen die zusätzlichen Bedingungen.
  have h₄ : singles (fun z => (g z = z ∧ z ∉ K ∧ x + z ∉ K) ∧ y + z ∈ K) =
      singles (fun z => g z = z ∧ y + z ∈ K) :=
    freePair_singles_congr (fun z =>
      ⟨fun h => ⟨h.1.1, h.2⟩,
        fun h => ⟨⟨h.1, freeTripleId_notMem_of_translate K hy h.2,
          fun hxz => freeTripleId_translates_disjoint K hxy hxz h.2⟩, h.2⟩⟩)
  have h₅ : singles (fun z =>
        ((g z = z ∧ z ∉ K ∧ x + z ∉ K) ∧ y + z ∉ K) ∧ x + y + z ∈ K) =
      singles (fun z => g z = z ∧ x + y + z ∈ K) :=
    freePair_singles_congr (fun z =>
      ⟨fun h => ⟨h.1.1.1, h.2⟩,
        fun h => ⟨⟨⟨h.1, hsumZ z h.2, hsumX z h.2⟩, hsumY z h.2⟩, h.2⟩⟩)
  have h₆ : singles (fun z =>
        ((g z = z ∧ z ∉ K ∧ x + z ∉ K) ∧ y + z ∉ K) ∧ x + y + z ∉ K) =
      singles (fun z =>
        g z = z ∧ z ∉ K ∧ x + z ∉ K ∧ y + z ∉ K ∧ x + y + z ∉ K) :=
    freePair_singles_congr (fun z =>
      ⟨fun h => ⟨h.1.1.1, h.1.1.2.1, h.1.1.2.2, h.1.2, h.2⟩,
        fun h => ⟨⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2⟩⟩)
  -- Verschiebungen um Fixvektoren erhalten die Anzahl.
  have h₇ : singles (fun z => g z = z ∧ y + z ∈ K) =
      singles (fun z => g z = z ∧ z ∈ K) :=
    freePair_singles_translate K g hgy
  have h₈ : singles (fun z => g z = z ∧ x + y + z ∈ K) =
      singles (fun z => g z = z ∧ z ∈ K) :=
    freePair_singles_translate K g hgxy
  omega

/-! ## Die Zahl der freien Tripel -/

/-- Zahl der Tripel von Fixvektoren, deren Erzeugnis `K` nur in null trifft. -/
theorem free_triples_id {d : ℕ} (K : Plane d) (g : BasisChange d) :
    triples (fun x y z => FreeTriple K x y z ∧ g x = x ∧ g y = y ∧ g z = z) =
      let n := singles (fun x => g x = x)
      let m := singles (fun x => g x = x ∧ x ∈ K)
      (n-m) * (n-2*m)*(n-4*m) := by
  have hmain :
      triples (fun x y z => FreeTriple K x y z ∧ g x = x ∧ g y = y ∧ g z = z) =
        pairs (fun x y => (x ∉ K ∧ y ∉ K ∧ x+y ∉ K) ∧ g x = x ∧ g y = y) *
          (singles (fun x => g x = x) -
            4 * singles (fun x => g x = x ∧ x ∈ K)) := by
    refine freeTripleId_triples_of_const _ _ _ ?_ ?_
    · -- Über jedem freien Paar hat die Faser dieselbe Größe.
      intro x y h
      have hf := freeTripleId_fiber_card K g h.2.1 h.2.2 h.1.1 h.1.2.1 h.1.2.2
      have he : singles (fun z =>
            FreeTriple K x y z ∧ g x = x ∧ g y = y ∧ g z = z) =
          singles (fun z =>
            g z = z ∧ z ∉ K ∧ x + z ∉ K ∧ y + z ∉ K ∧ x + y + z ∉ K) :=
        freePair_singles_congr (fun z =>
          ⟨fun k => ⟨k.2.2.2, k.1.2⟩,
            fun k => ⟨⟨h.1, k.2⟩, h.2.1, h.2.2, k.1⟩⟩)
      have hc : singles (fun z =>
            g z = z ∧ z ∉ K ∧ x + z ∉ K ∧ y + z ∉ K ∧ x + y + z ∉ K) =
          singles (fun x => g x = x) -
            4 * singles (fun x => g x = x ∧ x ∈ K) := by
        omega
      exact he.trans hc
    · -- Über allen anderen Paaren ist die Faser leer.
      intro x y h z k
      exact h ⟨k.1.1, k.2.1, k.2.2.1⟩
  -- Die Zahl der freien Paare ist bereits bekannt.
  have hpairs :
      pairs (fun x y => (x ∉ K ∧ y ∉ K ∧ x+y ∉ K) ∧ g x = x ∧ g y = y) =
        (singles (fun x => g x = x) - singles (fun x => g x = x ∧ x ∈ K)) *
          (singles (fun x => g x = x) -
            2 * singles (fun x => g x = x ∧ x ∈ K)) :=
    free_pairs_id K g
  rw [hpairs] at hmain
  exact hmain

end Gruppen2048.Binary.Space
