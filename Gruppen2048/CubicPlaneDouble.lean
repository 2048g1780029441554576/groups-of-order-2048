module

public import Gruppen2048.CubicPlaneKeys

/-! Die gemischte Beschreibung trifft jeden ihrer Schlüssel genau zweimal,
und reine und gemischte Schlüssel sind stets verschieden. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Plane

open Intrinsic

variable {d : ℕ} {P : First d}

/-- Ein Typ, der aus genau zwei verschiedenen Elementen besteht, hat die
Kardinalität zwei. -/
theorem card_eq_two_of_pair {α : Type*} (x y : α) (hxy : x ≠ y)
    (h : ∀ z : α, z = x ∨ z = y) : Nat.card α = 2 := by
  have hf : Function.Bijective (fun i : Bool => cond i y x) := by
    constructor
    · intro i j hij
      cases i <;> cases j
      · rfl
      · exact (hxy hij).elim
      · exact (hxy hij.symm).elim
      · rfl
    · intro z
      rcases h z with hz | hz
      · exact ⟨false, hz.symm⟩
      · exact ⟨true, hz.symm⟩
  calc
    Nat.card α = Nat.card Bool := (Nat.card_congr (Equiv.ofBijective _ hf)).symm
    _ = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Das Vertauschen der beiden Geraden einer gemischten Beschreibung. -/
def Mixed.swap (a : Mixed P) : Mixed P where
  u := a.v
  v := a.u
  ne := a.ne.symm
  fixed := by
    have h := a.fixed
    rw [mixedTensor_swap a.u.l a.v.l a.u.b a.v.b] at h
    exact h

/-- Zweimaliges Vertauschen ändert nichts. -/
theorem Mixed.swap_swap (a : Mixed P) : a.swap.swap = a :=
  Mixed.ext rfl rfl

/-- Das Vertauschen hat keinen Fixpunkt, da die Geraden verschieden sind. -/
theorem Mixed.swap_ne (a : Mixed P) : a.swap ≠ a := by
  intro h
  have hl : a.v.l = a.u.l := congrArg (fun x : Mixed P => x.u.l) h
  exact a.ne hl.symm

/-- Das Vertauschen erhält den Schlüssel. -/
theorem Mixed.key_swap (a : Mixed P) : a.swap.key = a.key :=
  (Mixed.key_eq a.swap a).mpr (Or.inr ⟨rfl, rfl⟩)

/-- Zwei gemischte Beschreibungen haben genau dann denselben Schlüssel, wenn
sie bis auf Vertauschen übereinstimmen. -/
theorem Mixed.key_eq_iff (a b : Mixed P) :
    b.key = a.key ↔ b = a ∨ b = a.swap := by
  constructor
  · intro h
    rcases (Mixed.key_eq b a).mp h with h | h
    · exact Or.inl (Mixed.ext h.1 h.2)
    · exact Or.inr (Mixed.ext h.1 h.2)
  · rintro (h | h)
    · rw [h]
    · rw [h]
      exact a.key_swap

/-- Jeder gemischte Schlüssel besitzt genau zwei geordnete Beschreibungen. -/
theorem Mixed.two (a : Mixed P) :
    Nat.card {b : Mixed P // b.key = a.key} = 2 := by
  refine card_eq_two_of_pair ⟨a, rfl⟩ ⟨a.swap, a.key_swap⟩ ?_ ?_
  · intro h
    have hv : a = a.swap := congrArg Subtype.val h
    exact a.swap_ne hv.symm
  · rintro ⟨b, hb⟩
    rcases (Mixed.key_eq_iff a b).mp hb with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)

/-- Reine und gemischte Schlüssel sind verschieden: Im Träger der reinen Form
verschwindet die zweite Komponente, in dem der gemischten Form nicht. -/
theorem disjoint_keys (a : Pure P) (b : Mixed P) : a.key ≠ b.key := by
  intro h
  have ht : pureTensor a.l a.g a.b = mixedTensor b.u.l b.v.l b.u.b b.v.b :=
    congrArg (fun x : High P => x.val.t) h
  -- Der erste Erzeuger der gemischten Form liegt im gemeinsamen Träger.
  have hm := (mixedSpan_generators_mem b.u.l b.v.l b.u.b b.v.b b.ne
    b.u.nz b.u.ne b.v.nz b.v.ne).1
  rw [← ht, pureTensor_span a.l a.g a.b a.hl a.hg a.ne a.hb] at hm
  obtain ⟨c, e, hce⟩ := Submodule.mem_span_pair.mp hm
  -- Der Vergleich der zweiten Komponenten liefert den Widerspruch.
  have hs := congrArg (fun x : Target d => x.2) hce
  change c • (0 : F) + e • (0 : F) = 1 at hs
  have hz : c • (0 : F) + e • (0 : F) = 0 := by
    rw [smul_zero c, smul_zero e, add_zero]
  have h01 : (0 : F) = 1 := hz.symm.trans hs
  first
    | exact zero_ne_one h01
    | exact absurd h01 (by decide)

/-- Die Bilder der beiden Abbildungen sind disjunkt. -/
theorem disjoint_ranges (P : First d) :
    Disjoint (Set.range (Pure.key (P := P))) (Set.range (Mixed.key (P := P))) := by
  refine Set.disjoint_left.mpr ?_
  rintro x ⟨a, ha⟩ ⟨b, hb⟩
  exact disjoint_keys a b (ha.trans hb.symm)

end Gruppen2048.Binary.Third.Plane
