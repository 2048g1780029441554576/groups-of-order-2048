module

public import Gruppen2048.PcSpaceBad

/-!
# Bahnen durch einen festen Punkt

Trifft jeder zulässige Unterraum die ausgeschlossene Ebene K in höchstens
einer Richtung, so entsprechen die Bahnen, die den Schnitt durch einen
Punkt f von K treffen, genau den Bahnen dieses Schnitts unter dem
Stabilisator von f.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

/-- Enthält U den Punkt f, so trifft auch die Bahn von f den Unterraum U. -/
private theorem meets_of_mem {A : Type} [Group A] {d : ℕ} (ρ : A →* BasisChange d)
    {f : Vec d} {U : Plane d} (h : f ∈ U) : meets ρ f U := by
  have e : ρ 1 f = f := by
    rw [map_one]
    rfl
  refine ⟨1, ?_⟩
  rw [e]
  exact h

/-- Rang und Echtheit übertragen sich auf das Urbild unter der Wirkung. -/
private theorem properRank_transport {A : Type} [Group A] {d : ℕ}
    (ρ : A →* BasisChange d) {K : Plane d} (hp : Preserves ρ K) {k : ℕ} (a : A)
    {U W : Plane d} (h : ∀ v, v ∈ U ↔ ρ a v ∈ W) (hW : properRank k K W) :
    properRank k K U := by
  have hW' : rankOf W = k ∧ ¬ K ≤ W := hW
  have hr : rankOf U = k := (rankOf_eq (ρ a) h).trans hW'.1
  have hn : ¬ K ≤ U := by
    intro hU
    apply hW'.2
    intro w hw
    obtain ⟨v, rfl⟩ := (ρ a).surjective w
    exact (h v).mp (hU ((hp a v).mpr hw))
  exact ⟨hr, hn⟩

/-- Die Inklusion induziert eine Abbildung von den Bahnen des Stabilisators
in die Bahnen der ganzen Gruppe. -/
private def pointMap {A : Type} [Group A] {d : ℕ} (ρ : A →* BasisChange d)
    (f : Vec d) {P R : Plane d → Prop} (h : ∀ U, R U → P U) :
    Spaces (onPoint ρ f) R → Spaces ρ P :=
  Quotient.lift
    (fun U : {U : Plane d // R U} =>
      Quotient.mk (imageRel ρ P) ⟨U.val, h U.val U.property⟩)
    (by
      intro U W hr
      have hs : ∃ a : pointGroup ρ f, ∀ v, v ∈ U.val ↔ ρ a.val v ∈ W.val := hr
      obtain ⟨a, ha⟩ := hs
      exact (space_eq_iff ρ P ⟨U.val, h U.val U.property⟩
        ⟨W.val, h W.val W.property⟩).mpr ⟨a.val, fun v => ha v⟩)

/-- Die Abbildung vom Schnitt durch f in die Bahnen, die ihn treffen. -/
private def sliceMap {A : Type} [Group A] {d : ℕ} (ρ : A →* BasisChange d)
    (K : Plane d) (f : Vec d) (k : ℕ) :
    Spaces (onPoint ρ f) (fun U => properRank k K U ∧ f ∈ U) →
      Spaces ρ (fun U => properRank k K U ∧ meets ρ f U) :=
  pointMap (P := fun U => properRank k K U ∧ meets ρ f U)
    (R := fun U => properRank k K U ∧ f ∈ U) ρ f
    (fun _ h => ⟨h.1, meets_of_mem ρ h.2⟩)

/-- Ein Gruppenelement zwischen zwei Unterräumen des Schnitts fixiert
bereits den Punkt f. Daher fallen keine Bahnen zusammen. -/
private theorem sliceMap_injective {A : Type} [Group A] {d : ℕ}
    (ρ : A →* BasisChange d) {K : Plane d} (hp : Preserves ρ K)
    (hu : UniqueIntersection K) {f : Vec d} (hf : f ∈ K) (hne : f ≠ 0) (k : ℕ) :
    Function.Injective (sliceMap ρ K f k) := by
  intro x y e
  obtain ⟨U, rfl⟩ := Quotient.exists_rep x
  obtain ⟨W, rfl⟩ := Quotient.exists_rep y
  have hUf : f ∈ U.val := U.property.2
  have hWf : f ∈ W.val := W.property.2
  have hWr : rankOf W.val = k ∧ ¬ K ≤ W.val := W.property.1
  have hr : ∃ a : A, ∀ v, v ∈ U.val ↔ ρ a v ∈ W.val :=
    (space_eq_iff ρ (fun X => properRank k K X ∧ meets ρ f X)
      ⟨U.val, ⟨U.property.1, meets_of_mem ρ hUf⟩⟩
      ⟨W.val, ⟨W.property.1, meets_of_mem ρ hWf⟩⟩).mp e
  obtain ⟨a, ha⟩ := hr
  -- Das Bild von f liegt ebenfalls im Schnitt von K und W.
  have hW : ρ a f ∈ W.val := (ha f).mp hUf
  have hK : ρ a f ∈ K := (hp a f).mp hf
  have h0 : ρ a f ≠ 0 := fun hz =>
    hne ((ρ a).injective (hz.trans (map_zero (ρ a)).symm))
  have hs : ρ a f = f := hu W.val hWr.2 (ρ a f) hK hW h0 f hf hWf hne
  have hm : a ∈ pointGroup ρ f := hs
  exact (space_eq_iff (onPoint ρ f) (fun X => properRank k K X ∧ f ∈ X) U W).mpr
    ⟨⟨a, hm⟩, fun v => ha v⟩

/-- Jede Bahn, die den Schnitt trifft, besitzt einen Vertreter durch f,
nämlich das Urbild unter dem passenden Gruppenelement. -/
private theorem sliceMap_surjective {A : Type} [Group A] {d : ℕ}
    (ρ : A →* BasisChange d) {K : Plane d} (hp : Preserves ρ K)
    (f : Vec d) (k : ℕ) :
    Function.Surjective (sliceMap ρ K f k) := by
  intro y
  obtain ⟨W, rfl⟩ := Quotient.exists_rep y
  have hm : ∃ a : A, ρ a f ∈ W.val := W.property.2
  obtain ⟨a, ha⟩ := hm
  obtain ⟨U, hU⟩ : ∃ U : Plane d, ∀ v, v ∈ U ↔ ρ a v ∈ W.val :=
    ⟨Submodule.comap (ρ a).toLinearMap W.val, fun _ => Iff.rfl⟩
  have hr : properRank k K U := properRank_transport ρ hp a hU W.property.1
  have hUf : f ∈ U := (hU f).mpr ha
  refine ⟨Quotient.mk (imageRel (onPoint ρ f) (fun X => properRank k K X ∧ f ∈ X))
    ⟨U, ⟨hr, hUf⟩⟩, ?_⟩
  exact (space_eq_iff ρ (fun X => properRank k K X ∧ meets ρ f X)
    ⟨U, ⟨hr, meets_of_mem ρ hUf⟩⟩ W).mpr ⟨a, hU⟩

/-- Der Schnitt durch f modulo Stabilisator ist gleichwertig zur Menge
aller Bahnen, die diesen Schnitt treffen. -/
private noncomputable def pointEquiv {A : Type} [Group A] {d : ℕ}
    (ρ : A →* BasisChange d) {K : Plane d} (hp : Preserves ρ K)
    (hu : UniqueIntersection K) {f : Vec d} (hf : f ∈ K) (hne : f ≠ 0) (k : ℕ) :
    Spaces (onPoint ρ f) (fun U => properRank k K U ∧ f ∈ U) ≃
      Spaces ρ (fun U => properRank k K U ∧ meets ρ f U) :=
  Equiv.ofBijective (sliceMap ρ K f k)
    ⟨sliceMap_injective ρ hp hu hf hne k, sliceMap_surjective ρ hp f k⟩

/-- Die Bahnen, die den Schnitt durch f treffen, werden durch die Bahnen
des Stabilisators von f auf diesem Schnitt gezählt. -/
theorem number_point {A : Type} [Group A] {d : ℕ} (ρ : A →* BasisChange d)
    {K : Plane d} (hp : Preserves ρ K) (hu : UniqueIntersection K)
    {f : Vec d} (hf : f ∈ K) (hne : f ≠ 0) (k : ℕ) :
    number ρ (fun U => properRank k K U ∧ meets ρ f U) =
      number (onPoint ρ f) (fun U => properRank k K U ∧ f ∈ U) := by
  unfold number
  exact (Nat.card_congr (pointEquiv ρ hp hu hf hne k)).symm

end Gruppen2048.Binary.Space
