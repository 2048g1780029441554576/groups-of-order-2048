module

public import Gruppen2048.PcLabelMap

/-!
# Markenräume für Teilmengen der Isomorphietypen

Im Unterschied zu `label_surjection` wird hier nicht verlangt, dass jede Gruppe
mit Profil `p` eine Marke trägt. Die Marken bilden dann surjektiv auf die Menge
`labelSet p P` derjenigen Isomorphietypen ab, die überhaupt eine Marke tragen.
Schließen sich zwei Markierungen gegenseitig aus, so sind die zugehörigen
Mengen disjunkt, und ihre Anzahlen dürfen addiert werden.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Die Isomorphietypen mit Profil `p`, die einen Vertreter mit einer Marke
bezüglich `P` besitzen. -/
def labelSet {X : Type} (p : List ℕ) (P : (G : Type) → [Group G] → X → Prop) :
    Set {t : T // profile t = p} :=
  {z | ∃ (a : Law 2048) (x : X), isoType a = z.val ∧ P (Carrier a) x}

/-- Die Zugehörigkeit zu `labelSet` in ausgeschriebener Form. -/
theorem labelSet_iff {X : Type} {p : List ℕ}
    {P : (G : Type) → [Group G] → X → Prop} {z : {t : T // profile t = p}} :
    z ∈ labelSet p P ↔
      ∃ (a : Law 2048) (x : X), isoType a = z.val ∧ P (Carrier a) x :=
  Iff.rfl

/-- Jeder Vertreter eines Isomorphietyps mit Profil `p` hat die Gestalt `p`. -/
theorem labelSet_shape {p : List ℕ} {z : {t : T // profile t = p}} {a : Law 2048}
    (h : isoType a = z.val) : HasShape (Carrier a) p := by
  have hprof : profile (isoType a) = p := (congrArg profile h).trans z.property
  rw [← hprof]
  exact actual_shape a

/-- Ist die Markierung invariant unter Isomorphie, so lässt sich die
Zugehörigkeit zu `labelSet` an einem beliebigen Vertreter ablesen. -/
theorem labelSet_mem {X : Type} {p : List ℕ} {P : (G : Type) → [Group G] → X → Prop}
    (hi : ∀ {G H : Type} [Group G] [Group H] {x : X}, P G x → (G ≃* H) → P H x)
    {z : {t : T // profile t = p}} {a : Law 2048} (h : isoType a = z.val) :
    z ∈ labelSet p P ↔ ∃ x, P (Carrier a) x := by
  constructor
  · -- Die Marke wird vom gegebenen Vertreter auf `a` übertragen.
    intro hz
    obtain ⟨b, x, hb, hx⟩ := labelSet_iff.mp hz
    obtain ⟨e⟩ := (isoType_eq_iff b a).mp (hb.trans h.symm)
    exact ⟨x, hi hx e⟩
  · rintro ⟨x, hx⟩
    exact labelSet_iff.mpr ⟨a, x, h, hx⟩

/-- Ist jede Marke durch eine Gruppe mit Profil `p` realisiert und legt eine
Marke die Gruppe bis auf Isomorphie fest, so gibt es eine surjektive Abbildung
von den Marken auf `labelSet p P`. Zwei Marken haben genau dann dasselbe Bild,
wenn eine endliche Gruppe mit Profil `p` beide Marken trägt. -/
theorem labelSet_surjection {X : Type} (p : List ℕ)
    (P : (G : Type) → [Group G] → X → Prop)
    (hp : ∀ x ∈ p, 0 < x) (hs : p.sum = 11)
    (hr : ∀ x, ∃ (G : Type) (_ : Group G), HasShape G p ∧ P G x)
    (hi : ∀ {G H : Type} [Group G] [Group H] {x : X}, P G x → (G ≃* H) → P H x)
    (hu : ∀ {G H : Type} [Group G] [Group H] [Finite G] [Finite H] {x : X},
      HasShape G p → HasShape H p → P G x → P H x → Nonempty (G ≃* H)) :
    ∃ f : X → ↥(labelSet p P), Function.Surjective f ∧
      ∀ x y, f x = f y ↔ ∃ (G : Type) (_ : Group G) (_ : Finite G),
        HasShape G p ∧ P G x ∧ P G y := by
  -- Jede Marke wird durch eine Gruppentafel mit dem richtigen Profil vertreten.
  have key : ∀ x : X, ∃ t : ↥(labelSet p P), ∃ a : Law 2048,
      isoType a = t.1.1 ∧ HasShape (Carrier a) p ∧ P (Carrier a) x := by
    intro x
    obtain ⟨G, hG, hshape, hlabel⟩ := hr x
    have hcard : Nat.card G = 2048 := by
      have h := shape_card hshape
      rw [hs] at h
      exact h.trans rfl
    have hfin : Finite G := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨a, ⟨e⟩⟩ := represented G hcard
    have hshape' : HasShape (Carrier a) p := shape_of_iso e.symm hshape
    have hprof : profile (isoType a) = p := (shape_iff_profile a p hp).mp hshape'
    have hlabel' : P (Carrier a) x := hi hlabel e.symm
    have hmem : (⟨isoType a, hprof⟩ : {t : T // profile t = p}) ∈ labelSet p P :=
      labelSet_iff.mpr ⟨a, x, rfl, hlabel'⟩
    exact ⟨⟨⟨isoType a, hprof⟩, hmem⟩, a, rfl, hshape', hlabel'⟩
  choose f a ha hg hf using key
  refine ⟨f, ?_, ?_⟩
  · -- Surjektivität: Jeder Typ der Menge besitzt einen Vertreter mit Marke,
    -- und diese Marke wird auf den Typ des Vertreters abgebildet.
    intro z
    obtain ⟨b, x, hb, hx⟩ := labelSet_iff.mp z.property
    have hshape : HasShape (Carrier b) p := labelSet_shape hb
    have h1 : isoType (a x) = isoType b :=
      (isoType_eq_iff _ _).mpr (hu (hg x) hshape (hf x) hx)
    exact ⟨x, Subtype.ext (Subtype.ext ((ha x).symm.trans (h1.trans hb)))⟩
  · intro x y
    constructor
    · -- Gleiche Bilder: Der Vertreter von `y` trägt auch die Marke `x`.
      intro h
      have h0 : (f x).1.1 = (f y).1.1 := by rw [h]
      have h1 : isoType (a x) = isoType (a y) :=
        (ha x).trans (h0.trans (ha y).symm)
      obtain ⟨e⟩ := (isoType_eq_iff _ _).mp h1
      have h2 : P (Carrier (a y)) x := hi (hf x) e
      exact ⟨Carrier (a y), inferInstance, inferInstance, hg y, h2, hf y⟩
    · -- Eine gemeinsame Gruppe verbindet die beiden Vertreter.
      rintro ⟨G, hG, hfin, hshape, hx, hy⟩
      obtain ⟨e1⟩ := hu (hg x) hshape (hf x) hx
      obtain ⟨e2⟩ := hu hshape (hg y) hy (hf y)
      have h1 : isoType (a x) = isoType (a y) :=
        (isoType_eq_iff _ _).mpr ⟨e1.trans e2⟩
      exact Subtype.ext (Subtype.ext ((ha x).symm.trans (h1.trans (ha y))))

/-- Kann keine endliche Gruppe mit Profil `p` zugleich eine Marke bezüglich `P`
und eine Marke bezüglich `Q` tragen, so sind die zugehörigen Mengen von
Isomorphietypen disjunkt. Die Invarianz wird nur für `P` benötigt. -/
theorem labelSet_disjoint {X Y : Type} {p : List ℕ}
    {P : (G : Type) → [Group G] → X → Prop} {Q : (G : Type) → [Group G] → Y → Prop}
    (hi : ∀ {G H : Type} [Group G] [Group H] {x : X}, P G x → (G ≃* H) → P H x)
    (hd : ∀ (G : Type) [Group G] [Finite G], HasShape G p → ∀ x y, P G x → Q G y → False) :
    Disjoint (labelSet p P) (labelSet p Q) := by
  rw [Set.disjoint_left]
  intro z hzP hzQ
  -- Der Vertreter mit der Marke bezüglich `Q` trägt auch eine bezüglich `P`.
  obtain ⟨b, y, hb, hy⟩ := labelSet_iff.mp hzQ
  obtain ⟨x, hx⟩ := (labelSet_mem (P := P) hi hb).mp hzP
  exact hd (Carrier b) (labelSet_shape hb) x y hx hy

end Gruppen2048.PC
