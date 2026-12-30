module

public import Gruppen2048.CubicFoldCarrier
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Enthaltensein und Invarianz der erzeugten Unterräume werden auf
Rangberechnungen gepackter Listen zurückgeführt.

Vorausgesetzt wird, dass `actTarget`, `actTarget_ok`, `DualColumns`,
`pullPair` und `Stable` über `CubicFoldCarrier` erreichbar sind. Andernfalls
ist das Modul, das sie definiert, oben zusätzlich zu importieren. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

open Gruppen2048.Binary.Third.Interval

/-- Der Zielraum aus Linearform und Skalar ist endlichdimensional. -/
theorem carrier_target_finite (d : ℕ) : Module.Finite F (Target d) := by
  have : Module.Finite F (Vec (d+1)) :=
    inferInstanceAs (Module.Finite F (Fin (d+1) → F))
  exact Module.Finite.equiv (targetCodec d).symm

/-- Das Aneinanderhängen von Listen entspricht der Summe der Unterräume. -/
theorem carrier_append (d : ℕ) (xs ys : List ℕ) :
    carrier d (xs ++ ys) = carrier d xs ⊔ carrier d ys := by
  have h : vectors (targetCodec d) (xs ++ ys) =
      vectors (targetCodec d) xs ∪ vectors (targetCodec d) ys := by
    ext v
    change (∃ x ∈ xs ++ ys, targetCodec d v = unpack (d+1) x) ↔
      (∃ x ∈ xs, targetCodec d v = unpack (d+1) x) ∨
        ∃ x ∈ ys, targetCodec d v = unpack (d+1) x
    simp only [List.mem_append, or_and_right, exists_or]
  unfold carrier
  rw [h, Submodule.span_union]

/-- Der linke Teil einer Liste erzeugt einen Teilraum des Ganzen. -/
theorem carrier_le_append_left (d : ℕ) (xs ys : List ℕ) :
    carrier d xs ≤ carrier d (xs ++ ys) := by
  rw [carrier_append]
  exact le_sup_left

/-- Der rechte Teil einer Liste erzeugt einen Teilraum des Ganzen. -/
theorem carrier_le_append_right (d : ℕ) (xs ys : List ℕ) :
    carrier d ys ≤ carrier d (xs ++ ys) := by
  rw [carrier_append]
  exact le_sup_right

/-- Enthaltensein gilt genau dann, wenn die zusätzlichen Vektoren
den Rang nicht vergrößern. -/
theorem carrier_le_iff (d : ℕ) (xs ys : List ℕ) :
    carrier d xs ≤ carrier d ys ↔
      boundedRank (d+1) (xs ++ ys) = boundedRank (d+1) ys := by
  have : Module.Finite F (Target d) := carrier_target_finite d
  constructor
  · intro h
    have he : carrier d (xs ++ ys) = carrier d ys := by
      rw [carrier_append]
      exact sup_eq_right.mpr h
    rw [carrier_rank, carrier_rank, he]
  · intro h
    rw [carrier_rank, carrier_rank] at h
    -- In der Kette carrier ys ≤ carrier (xs ++ ys) stimmen die Dimensionen überein.
    have he : carrier d ys = carrier d (xs ++ ys) :=
      Submodule.eq_of_le_of_finrank_eq (carrier_le_append_right d xs ys) h.symm
    exact (carrier_le_append_left d xs ys).trans (le_of_eq he.symm)

/-- Zwei Listen erzeugen genau dann denselben Unterraum, wenn keine
den Rang der anderen vergrößert. -/
theorem carrier_eq_iff (d : ℕ) (xs ys : List ℕ) :
    carrier d xs = carrier d ys ↔
      boundedRank (d+1) (xs ++ ys) = boundedRank (d+1) ys ∧
        boundedRank (d+1) (ys ++ xs) = boundedRank (d+1) xs :=
  le_antisymm_iff.trans
    (and_congr (carrier_le_iff d xs ys) (carrier_le_iff d ys xs))

/-- Die gepackte Wirkung auf der Liste erzeugt das Bild des Unterraums. -/
theorem carrier_act {d : ℕ} {P : First d} {gs : List ℕ}
    (hg : DualColumns P gs) (xs : List ℕ) :
    carrier d (xs.map (actTarget d gs)) = (carrier d xs).map (pullPair P) := by
  unfold carrier
  rw [Submodule.map_span]
  apply congrArg (Submodule.span F)
  ext w
  constructor
  · rintro ⟨y, hy, he⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    -- Das Urbild ist der durch x kodierte Zielvektor.
    have hu : unpack (d+1) x =
        targetMap d ((targetCodec d).symm (unpack (d+1) x)) :=
      ((targetCodec d).apply_symm_apply _).symm
    have hw : targetMap d w = unpack (d+1) (actTarget d gs x) := he
    refine ⟨(targetCodec d).symm (unpack (d+1) x), ?_, ?_⟩
    · change ∃ y ∈ xs, targetCodec d ((targetCodec d).symm (unpack (d+1) x)) =
        unpack (d+1) y
      exact ⟨x, hx, (targetCodec d).apply_symm_apply _⟩
    · apply targetMap_injective d
      exact (actTarget_ok hg hu).symm.trans hw.symm
  · rintro ⟨u, ⟨x, hx, he⟩, rfl⟩
    have hu : unpack (d+1) x = targetMap d u := he.symm
    change ∃ y ∈ xs.map (actTarget d gs),
      targetCodec d (pullPair P u) = unpack (d+1) y
    exact ⟨actTarget d gs x, List.mem_map.mpr ⟨x, hx, rfl⟩,
      (actTarget_ok hg hu).symm⟩

/-- Ob das Bild eines Unterraums in einem zweiten liegt,
entscheidet ein Rangvergleich. -/
theorem carrier_act_le_iff {d : ℕ} {P : First d} {gs : List ℕ}
    (hg : DualColumns P gs) (xs ys : List ℕ) :
    (carrier d xs).map (pullPair P) ≤ carrier d ys ↔
      boundedRank (d+1) (xs.map (actTarget d gs) ++ ys) =
        boundedRank (d+1) ys := by
  rw [← carrier_act hg]
  exact carrier_le_iff d (xs.map (actTarget d gs)) ys

/-- Invarianz unter dem Rückzug ist eine Rangbedingung an die Liste
zusammen mit ihrem Bild. -/
theorem carrier_stable {d : ℕ} {P : First d} {gs : List ℕ}
    (hg : DualColumns P gs) (xs : List ℕ) :
    Stable (pullPair P) (carrier d xs) ↔
      boundedRank (d+1) (xs.map (actTarget d gs) ++ xs) =
        boundedRank (d+1) xs := by
  refine Iff.trans ?_ (carrier_act_le_iff hg xs xs)
  constructor
  · intro h w hw
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hw
    exact h x hx
  · intro h
    change ∀ x ∈ carrier d xs, pullPair P x ∈ carrier d xs
    intro x hx
    exact h (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)

end Gruppen2048.Binary.Third.Pairing.Fold
