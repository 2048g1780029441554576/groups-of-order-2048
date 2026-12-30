module

public import Gruppen2048.PcCountLabels

/-!
Abstrakte Markenräume für Isomorphietypen mit vorgegebenem Profil.
Im Unterschied zu `PcCountLabels` dürfen die Marken einen beliebigen Typ `X`
bilden, und verschiedene Marken dürfen denselben Isomorphietyp beschreiben.
Die Marken bilden dann surjektiv auf die Isomorphietypen ab, und zwei Marken
haben genau dann dasselbe Bild, wenn eine gemeinsame Gruppe beide trägt.

Hinweise: Der Namensraum ist `Gruppen2048.PC`, wie in `PcCountLabels`.
In der Voraussetzung `hu` steht nach den Bindern ein Komma statt eines Pfeils,
da `∀ … →` syntaktisch nicht zulässig ist.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Ist jede Marke durch eine Gruppe mit Profil `p` realisiert, trägt jede
solche Gruppe eine Marke und legt eine Marke die Gruppe bis auf Isomorphie fest,
so gibt es eine surjektive Abbildung von den Marken auf die Isomorphietypen mit
Profil `p`. Zwei Marken haben genau dann dasselbe Bild, wenn eine endliche
Gruppe mit Profil `p` beide Marken trägt. -/
theorem label_surjection {X : Type} (p : List ℕ)
    (P : (G : Type) → [Group G] → X → Prop)
    (hp : ∀ x ∈ p, 0 < x) (hs : p.sum = 11)
    (hc : ∀ (G : Type) [Group G] [Finite G], HasShape G p → ∃ x, P G x)
    (hr : ∀ x, ∃ (G : Type) (_ : Group G), HasShape G p ∧ P G x)
    (hi : ∀ {G H : Type} [Group G] [Group H] {x : X}, P G x → (G ≃* H) → P H x)
    (hu : ∀ {G H : Type} [Group G] [Group H] [Finite G] [Finite H] {x : X},
      HasShape G p → HasShape H p → P G x → P H x → Nonempty (G ≃* H)) :
    ∃ f : X → {t : T // profile t = p}, Function.Surjective f ∧
      ∀ x y, f x = f y ↔ ∃ (G : Type) (_ : Group G) (_ : Finite G),
        HasShape G p ∧ P G x ∧ P G y := by
  -- Jede Marke wird durch eine Gruppentafel mit dem richtigen Profil vertreten.
  have key : ∀ x : X, ∃ t : {t : T // profile t = p}, ∃ a : Law 2048,
      isoType a = t.1 ∧ HasShape (Carrier a) p ∧ P (Carrier a) x := by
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
    exact ⟨⟨isoType a, hprof⟩, a, rfl, hshape', hi hlabel e.symm⟩
  choose f a ha hg hf using key
  refine ⟨f, ?_, ?_⟩
  · -- Surjektivität: Ein Vertreter des Typs trägt eine Marke, und diese Marke
    -- wird auf den Typ des Vertreters abgebildet.
    rintro ⟨t, ht⟩
    have hq : ∃ b : Law 2048, isoType b = t := Quotient.exists_rep t
    obtain ⟨b, rfl⟩ := hq
    have hshape : HasShape (Carrier b) p := by
      rw [← ht]
      exact actual_shape b
    obtain ⟨x, hx⟩ := hc (Carrier b) hshape
    have h1 : isoType (a x) = isoType b :=
      (isoType_eq_iff _ _).mpr (hu (hg x) hshape (hf x) hx)
    exact ⟨x, Subtype.ext ((ha x).symm.trans h1)⟩
  · intro x y
    constructor
    · -- Gleiche Bilder: Der Vertreter von `y` trägt auch die Marke `x`.
      intro h
      have h1 : isoType (a x) = isoType (a y) :=
        (ha x).trans ((congrArg Subtype.val h).trans (ha y).symm)
      obtain ⟨e⟩ := (isoType_eq_iff _ _).mp h1
      have h2 : P (Carrier (a y)) x := hi (hf x) e
      exact ⟨Carrier (a y), inferInstance, inferInstance, hg y, h2, hf y⟩
    · -- Eine gemeinsame Gruppe verbindet die beiden Vertreter.
      rintro ⟨G, hG, hfin, hshape, hx, hy⟩
      obtain ⟨e1⟩ := hu (hg x) hshape (hf x) hx
      obtain ⟨e2⟩ := hu hshape (hg y) hy (hf y)
      have h1 : isoType (a x) = isoType (a y) :=
        (isoType_eq_iff _ _).mpr ⟨e1.trans e2⟩
      exact Subtype.ext ((ha x).symm.trans (h1.trans (ha y)))

end Gruppen2048.PC
