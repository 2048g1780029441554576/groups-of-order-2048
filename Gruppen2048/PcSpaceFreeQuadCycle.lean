module

public import Gruppen2048.PcSpaceFreeTwo
public import Gruppen2048.PcSpaceSystems4

/-!
# Freie Quadrupel zu zwei zyklischen Blöcken

Gezählt werden die Quadrupel `(x, y, z, w)` mit `g x = y`, `g y = x + y`,
`g z = w` und `g w = z + w`, die modulo `K` frei sind. Dabei ist `K` unter dem
Basiswechsel `g` stabil.

Die Komponenten `x` und `z` bestimmen das Quadrupel. Ist `a` die Zahl aller
Lösungen der Rekursion `g (g x) = x + g x` und `b` die Zahl der Lösungen in `K`,
so gibt es `a - b` Möglichkeiten für `x`. Zu festem `x` sind für `z` vier
paarweise disjunkte Mengen verboten, die durch Verschiebung auseinander
hervorgehen. Also bleiben `a - 4 * b` Möglichkeiten für `z`.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {d : ℕ} (K : Plane d) (g : BasisChange d)

/-! ## Reduktion von Quadrupeln auf Paare -/

/-- Quadrupel, deren zweite und vierte Komponente die Bilder der ersten und
dritten unter `f` sind, werden durch die erste und dritte Komponente gezählt. -/
private theorem freeQuadCycle_quads_graph (f : Vec d → Vec d)
    (R : Vec d → Vec d → Vec d → Vec d → Prop) :
    quads (fun x y z w => f x = y ∧ f z = w ∧ R x y z w) =
      pairs (fun x z => R x (f x) z (f z)) := by
  -- Einsetzen der beiden Graphengleichungen.
  have aux : ∀ x y z w : Vec d, f x = y → f z = w → R x y z w →
      R x (f x) z (f z) := by
    intro x y z w hy hw h
    subst hy
    subst hw
    exact h
  let e : {u : Vec d × Vec d × Vec d × Vec d //
        f u.1 = u.2.1 ∧ f u.2.2.1 = u.2.2.2 ∧ R u.1 u.2.1 u.2.2.1 u.2.2.2} ≃
      {v : Vec d × Vec d // R v.1 (f v.1) v.2 (f v.2)} :=
    { toFun := fun u => ⟨(u.1.1, u.1.2.2.1),
        aux u.1.1 u.1.2.1 u.1.2.2.1 u.1.2.2.2 u.2.1 u.2.2.1 u.2.2.2⟩
      invFun := fun v => ⟨(v.1.1, f v.1.1, v.1.2, f v.1.2), rfl, rfl, v.2⟩
      left_inv := fun u =>
        Subtype.ext (Prod.ext rfl (Prod.ext u.2.1 (Prod.ext rfl u.2.2.1)))
      right_inv := fun _ => rfl }
  exact Nat.card_congr e

/-! ## Verschiebung um Lösungen der Rekursion -/

/-- Erfüllt `a` die zyklische Rekursion, so erfüllt `a + z` sie genau dann,
wenn `z` sie erfüllt. -/
private theorem freeQuadCycle_rec_add {a z : Vec d} (ha : g (g a) = a + g a) :
    g (g (a + z)) = (a + z) + g (a + z) ↔ g (g z) = z + g z := by
  have h1 : g (a + z) = g a + g z := map_add g a z
  have h2 : g (g a + g z) = g (g a) + g (g z) := map_add g (g a) (g z)
  have hadd : g (g (a + z)) = g (g a) + g (g z) :=
    (congrArg (fun v => g v) h1).trans h2
  have hsum : (a + z) + g (a + z) = (a + g a) + (z + g z) :=
    (congrArg (fun v => (a + z) + v) h1).trans
      (add_add_add_comm a z (g a) (g z))
  constructor
  · intro h
    rw [hadd, hsum, ha] at h
    exact add_left_cancel h
  · intro h
    rw [hadd, hsum, ha, h]

/-- Mit `x` erfüllt auch `g x` die zyklische Rekursion. -/
private theorem freeQuadCycle_rec_image {x : Vec d} (hx : g (g x) = x + g x) :
    g (g (g x)) = g x + g (g x) := by
  have h1 : g (g (g x)) = g (x + g x) := congrArg (fun v => g v) hx
  have h2 : g (x + g x) = g x + g (g x) := map_add g x (g x)
  exact h1.trans h2

/-- Verschiebung um eine Lösung `a` der Rekursion erhält die Zahl der Lösungen
in `K`. -/
private theorem freeQuadCycle_singles_translate {a : Vec d}
    (ha : g (g a) = a + g a) :
    singles (fun z => g (g z) = z + g z ∧ a + z ∈ K) =
      singles (fun z => g (g z) = z + g z ∧ z ∈ K) := by
  unfold singles
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.addLeft a) ?_)
  intro z
  change (g (g z) = z + g z ∧ a + z ∈ K) ↔
    (g (g (a + z)) = (a + z) + g (a + z) ∧ a + z ∈ K)
  exact ⟨fun h => ⟨(freeQuadCycle_rec_add g ha).mpr h.1, h.2⟩,
    fun h => ⟨(freeQuadCycle_rec_add g ha).mp h.1, h.2⟩⟩

/-! ## Disjunktheit der verbotenen Nebenklassen -/

/-- Über dem Körper mit zwei Elementen ist jeder Vektor zu sich selbst invers. -/
private theorem freeQuadCycle_add_self (z : Vec d) : z + z = 0 := by
  have h2 : (1 + 1 : F) = 0 := by
    decide
  calc
    z + z = (1 + 1 : F) • z := by rw [add_smul, one_smul]
    _ = 0 := by rw [h2, zero_smul]

/-- Liegt `a` nicht in `K`, wohl aber `a + z`, so liegt `z` nicht in `K`. -/
private theorem freeQuadCycle_notMem_of_translate {a z : Vec d}
    (ha : a ∉ K) (haz : a + z ∈ K) : z ∉ K := by
  intro hz
  have h := K.sub_mem haz hz
  rw [add_sub_cancel_right] at h
  exact ha h

/-- Liegt `a + b` nicht in `K`, so können `a + z` und `b + z` nicht beide in `K`
liegen. -/
private theorem freeQuadCycle_translates_disjoint {a b z : Vec d}
    (hab : a + b ∉ K) (haz : a + z ∈ K) : b + z ∉ K := by
  intro hbz
  have h := K.add_mem haz hbz
  have he : a + z + (b + z) = a + b := by
    rw [add_add_add_comm, freeQuadCycle_add_self, add_zero]
  rw [he] at h
  exact hab h

/-! ## Die Faser über einem festen Vektor -/

/-- Sind `x`, `y` und `x + y` außerhalb von `K` und haben die drei verschobenen
verbotenen Mengen dieselbe Größe wie die unverschobene, so zerfällt die
Lösungsmenge von `S` in die zulässigen Vektoren und vier gleich große Mengen. -/
private theorem freeQuadCycle_fiber_split (S : Vec d → Prop) {x y : Vec d}
    (hx : x ∉ K) (hy : y ∉ K) (hxy : x + y ∉ K)
    (tx : singles (fun z => S z ∧ x + z ∈ K) = singles (fun z => S z ∧ z ∈ K))
    (ty : singles (fun z => S z ∧ y + z ∈ K) = singles (fun z => S z ∧ z ∈ K))
    (txy : singles (fun z => S z ∧ x + y + z ∈ K) =
      singles (fun z => S z ∧ z ∈ K)) :
    singles (fun z => S z ∧ z ∉ K ∧ x + z ∉ K ∧ y + z ∉ K ∧ x + y + z ∉ K) +
        4 * singles (fun z => S z ∧ z ∈ K) =
      singles S := by
  -- Die vierte verbotene Menge ist zu den drei anderen disjunkt.
  have hsumZ : ∀ z : Vec d, x + y + z ∈ K → z ∉ K := by
    intro z h
    exact freeQuadCycle_notMem_of_translate K hxy h
  have hsumX : ∀ z : Vec d, x + y + z ∈ K → x + z ∉ K := by
    intro z h
    have he : x + y + z = y + (x + z) := by
      rw [add_comm x y, add_assoc]
    rw [he] at h
    exact freeQuadCycle_notMem_of_translate K hy h
  have hsumY : ∀ z : Vec d, x + y + z ∈ K → y + z ∉ K := by
    intro z h
    have he : x + y + z = x + (y + z) := add_assoc x y z
    rw [he] at h
    exact freeQuadCycle_notMem_of_translate K hx h
  -- Nacheinander wird nach den vier verbotenen Mengen zerlegt.
  have s₁ : singles S =
      singles (fun z => S z ∧ z ∈ K) + singles (fun z => S z ∧ z ∉ K) :=
    freePair_singles_split S (fun z => z ∈ K)
  have s₂ : singles (fun z => S z ∧ z ∉ K) =
      singles (fun z => (S z ∧ z ∉ K) ∧ x + z ∈ K) +
        singles (fun z => (S z ∧ z ∉ K) ∧ x + z ∉ K) :=
    freePair_singles_split (fun z => S z ∧ z ∉ K) (fun z => x + z ∈ K)
  have s₃ : singles (fun z => (S z ∧ z ∉ K) ∧ x + z ∉ K) =
      singles (fun z => ((S z ∧ z ∉ K) ∧ x + z ∉ K) ∧ y + z ∈ K) +
        singles (fun z => ((S z ∧ z ∉ K) ∧ x + z ∉ K) ∧ y + z ∉ K) :=
    freePair_singles_split (fun z => (S z ∧ z ∉ K) ∧ x + z ∉ K)
      (fun z => y + z ∈ K)
  have s₄ : singles (fun z => ((S z ∧ z ∉ K) ∧ x + z ∉ K) ∧ y + z ∉ K) =
      singles (fun z =>
          (((S z ∧ z ∉ K) ∧ x + z ∉ K) ∧ y + z ∉ K) ∧ x + y + z ∈ K) +
        singles (fun z =>
          (((S z ∧ z ∉ K) ∧ x + z ∉ K) ∧ y + z ∉ K) ∧ x + y + z ∉ K) :=
    freePair_singles_split
      (fun z => ((S z ∧ z ∉ K) ∧ x + z ∉ K) ∧ y + z ∉ K)
      (fun z => x + y + z ∈ K)
  -- Wegen der Disjunktheit entfallen die zusätzlichen Bedingungen.
  have e₂ : singles (fun z => (S z ∧ z ∉ K) ∧ x + z ∈ K) =
      singles (fun z => S z ∧ x + z ∈ K) :=
    freePair_singles_congr (fun z =>
      ⟨fun h => ⟨h.1.1, h.2⟩,
        fun h => ⟨⟨h.1, freeQuadCycle_notMem_of_translate K hx h.2⟩, h.2⟩⟩)
  have e₃ : singles (fun z => ((S z ∧ z ∉ K) ∧ x + z ∉ K) ∧ y + z ∈ K) =
      singles (fun z => S z ∧ y + z ∈ K) :=
    freePair_singles_congr (fun z =>
      ⟨fun h => ⟨h.1.1.1, h.2⟩,
        fun h => ⟨⟨⟨h.1, freeQuadCycle_notMem_of_translate K hy h.2⟩,
          fun hxz => freeQuadCycle_translates_disjoint K hxy hxz h.2⟩, h.2⟩⟩)
  have e₄ : singles (fun z =>
        (((S z ∧ z ∉ K) ∧ x + z ∉ K) ∧ y + z ∉ K) ∧ x + y + z ∈ K) =
      singles (fun z => S z ∧ x + y + z ∈ K) :=
    freePair_singles_congr (fun z =>
      ⟨fun h => ⟨h.1.1.1.1, h.2⟩,
        fun h => ⟨⟨⟨⟨h.1, hsumZ z h.2⟩, hsumX z h.2⟩, hsumY z h.2⟩, h.2⟩⟩)
  have e₅ : singles (fun z =>
        (((S z ∧ z ∉ K) ∧ x + z ∉ K) ∧ y + z ∉ K) ∧ x + y + z ∉ K) =
      singles (fun z =>
        S z ∧ z ∉ K ∧ x + z ∉ K ∧ y + z ∉ K ∧ x + y + z ∉ K) :=
    freePair_singles_congr (fun z =>
      ⟨fun h => ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩,
        fun h => ⟨⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2⟩⟩)
  omega

/-- Zu einer Lösung `x` der Rekursion außerhalb von `K` zerfallen alle Lösungen
in die zulässigen und in vier gleich große verbotene Mengen. -/
private theorem freeQuadCycle_fiber_card
    (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K) {x : Vec d}
    (hc : g (g x) = x + g x) (hx : x ∉ K) :
    singles (fun z => g (g z) = z + g z ∧
        z ∉ K ∧ x + z ∉ K ∧ g x + z ∉ K ∧ x + g x + z ∉ K) +
        4 * singles (fun z => g (g z) = z + g z ∧ z ∈ K) =
      singles (fun z => g (g z) = z + g z) := by
  -- Auch `g x` und `x + g x` lösen die Rekursion.
  have hi : g (g (g x)) = g x + g (g x) := freeQuadCycle_rec_image g hc
  have hs : g (g (x + g x)) = (x + g x) + g (x + g x) :=
    (freeQuadCycle_rec_add g hc).mpr hi
  exact freeQuadCycle_fiber_split K (fun z => g (g z) = z + g z) hx
    (freeCycle_image_not_mem K g hp hx)
    (freeCycle_sum_not_mem K g hp hc hx)
    (freeQuadCycle_singles_translate K g hc)
    (freeQuadCycle_singles_translate K g hi)
    (freeQuadCycle_singles_translate K g hs)

/-! ## Zählformel -/

/-- Zahl der modulo `K` freien Quadrupel zu zwei zyklischen Blöcken. -/
theorem free_quads_cycle (K : Plane d) (g : BasisChange d)
    (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K) :
    quads (fun x y z w =>
      (x ∉ K ∧ z ∉ K ∧ x + z ∉ K ∧ y + z ∉ K ∧ x + y + z ∉ K) ∧
        g x = y ∧ g y = x + y ∧ g z = w ∧ g w = z + w) =
      let a := solutions g [true,true]
      let b := singles (fun x => g (g x) = x + g x ∧ x ∈ K)
      (a-b) * (a-4*b) := by
  -- Die Graphenbedingungen werden nach vorn gezogen.
  have h₁ : quads (fun x y z w =>
        (x ∉ K ∧ z ∉ K ∧ x + z ∉ K ∧ y + z ∉ K ∧ x + y + z ∉ K) ∧
          g x = y ∧ g y = x + y ∧ g z = w ∧ g w = z + w) =
      quads (fun x y z w => g x = y ∧ g z = w ∧
        ((x ∉ K ∧ z ∉ K ∧ x + z ∉ K ∧ y + z ∉ K ∧ x + y + z ∉ K) ∧
          g y = x + y ∧ g w = z + w)) :=
    congrArg quads (funext fun x => funext fun y => funext fun z =>
      funext fun w => propext
        ⟨fun h => ⟨h.2.1, h.2.2.2.1, h.1, h.2.2.1, h.2.2.2.2⟩,
          fun h => ⟨h.2.2.1, h.1, h.2.2.2.1, h.2.1, h.2.2.2.2⟩⟩)
  -- Danach bestimmen `x` und `z` das ganze Quadrupel.
  have h₂ : quads (fun x y z w => g x = y ∧ g z = w ∧
        ((x ∉ K ∧ z ∉ K ∧ x + z ∉ K ∧ y + z ∉ K ∧ x + y + z ∉ K) ∧
          g y = x + y ∧ g w = z + w)) =
      pairs (fun x z =>
        (x ∉ K ∧ z ∉ K ∧ x + z ∉ K ∧ g x + z ∉ K ∧ x + g x + z ∉ K) ∧
          g (g x) = x + g x ∧ g (g z) = z + g z) :=
    freeQuadCycle_quads_graph (fun x => g x) (fun x y z w =>
      (x ∉ K ∧ z ∉ K ∧ x + z ∉ K ∧ y + z ∉ K ∧ x + y + z ∉ K) ∧
        g y = x + y ∧ g w = z + w)
  -- Die Paare werden faserweise über `x` gezählt.
  have hmain : pairs (fun x z =>
        (x ∉ K ∧ z ∉ K ∧ x + z ∉ K ∧ g x + z ∉ K ∧ x + g x + z ∉ K) ∧
          g (g x) = x + g x ∧ g (g z) = z + g z) =
      singles (fun x => g (g x) = x + g x ∧ x ∉ K) *
        (singles (fun x => g (g x) = x + g x) -
          4 * singles (fun x => g (g x) = x + g x ∧ x ∈ K)) := by
    refine freePair_pairs_of_const _ _ _ ?_ ?_
    · -- Über jeder Lösung außerhalb von `K` hat die Faser dieselbe Größe.
      intro x hx
      have hf := freeQuadCycle_fiber_card K g hp hx.1 hx.2
      have he : singles (fun z =>
            (x ∉ K ∧ z ∉ K ∧ x + z ∉ K ∧ g x + z ∉ K ∧ x + g x + z ∉ K) ∧
              g (g x) = x + g x ∧ g (g z) = z + g z) =
          singles (fun z => g (g z) = z + g z ∧
            z ∉ K ∧ x + z ∉ K ∧ g x + z ∉ K ∧ x + g x + z ∉ K) :=
        freePair_singles_congr (fun z =>
          ⟨fun k => ⟨k.2.2, k.1.2⟩,
            fun k => ⟨⟨hx.2, k.2⟩, hx.1, k.1⟩⟩)
      have hc : singles (fun z => g (g z) = z + g z ∧
            z ∉ K ∧ x + z ∉ K ∧ g x + z ∉ K ∧ x + g x + z ∉ K) =
          singles (fun x => g (g x) = x + g x) -
            4 * singles (fun x => g (g x) = x + g x ∧ x ∈ K) := by
        omega
      exact he.trans hc
    · -- Über allen anderen Vektoren ist die Faser leer.
      intro x hx z k
      exact hx ⟨k.2.1, k.1.1⟩
  -- Die Lösungen außerhalb von `K` bilden das Komplement.
  have hs : singles (fun x => g (g x) = x + g x) =
      singles (fun x => g (g x) = x + g x ∧ x ∈ K) +
        singles (fun x => g (g x) = x + g x ∧ x ∉ K) :=
    freePair_singles_split (fun x => g (g x) = x + g x) (fun x => x ∈ K)
  have ht : singles (fun x => g (g x) = x + g x) = solutions g [true,true] :=
    freeCycle_singles_total g
  have hd : singles (fun x => g (g x) = x + g x ∧ x ∉ K) =
      solutions g [true,true] -
        singles (fun x => g (g x) = x + g x ∧ x ∈ K) := by
    omega
  rw [hd, ht] at hmain
  exact h₁.trans (h₂.trans hmain)

end Gruppen2048.Binary.Space
