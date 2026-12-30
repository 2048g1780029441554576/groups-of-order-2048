module

public import Gruppen2048.PcFibreResidual
public import Gruppen2048.PcLayerMask

/-!
# Maskendarstellung der simultanen zentralen Hebungen

Die vorgegebenen Projektionen stimmen auf allen Erzeugern mit den
Projektionen der Präsentationen überein. Daher sind alle Koordinatenkerne
von Ordnung zwei. Die gemeinsame Liste der Relationswerte beschreibt die
gewählten Masken bezüglich dieser Koordinaten.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Die Bilder der Erzeuger bestimmen die Projektion eines Lifts. -/
theorem Presents.project_of_map {H K : Type} [Group H] [Group K] {rs ss : Code}
    {xs : List H} {ys : List K} {z : K} {φ : K →* H}
    (hp : Presents rs xs) (hq : Presents ss (ys ++ [z])) (hb : Bounded rs)
    (hl : LiftOf rs ss) (hm : ys.map φ = xs) (hz : φ z = 1) :
    Function.Surjective φ ∧ z ≠ 1 ∧ z ∈ Subgroup.center K ∧
      ∀ x : K, φ x = 1 ↔ x = 1 ∨ x = z := by
  obtain ⟨ψ,hψ,hmap,hne,hc,hker⟩ := hp.project hq hb hl
  have hz' : ψ z = 1 := (hker z).mpr (Or.inr rfl)
  have he : φ = ψ := hq.hom_ext_map (by
    simp only [List.map_append, List.map_cons, List.map_nil, hm, hmap, hz, hz'])
  rw [he]
  exact ⟨hψ,hne,hc,hker⟩

namespace Fibre

variable {H : Type} [Group H] {ι : Type} {G : ι → Type} [∀ i, Group (G i)]
  {π : ∀ i, G i →* H} {xs : List H} {ys : ∀ i, List (G i)} {rs : Code}
  {b : ι → ℕ} {z : ∀ i, G i}

theorem exists_masks (hp : Presents rs xs) (hb : Bounded rs)
    (hq : ∀ i, Presents (liftCode rs (b i)) (ys i ++ [z i]))
    (hm : ∀ i, (ys i).map (π i) = xs) (hz : ∀ i, π i (z i) = 1) :
    (∀ i, Function.Surjective (π i)) ∧
    (∀ i, Nat.card (π i).ker = 2) ∧
    (∀ i, (⟨z i,hz i⟩ : (π i).ker) ≠ 1) ∧
    (∀ i (x : (π i).ker), x = 1 ∨ x = ⟨z i,hz i⟩) ∧
    (∀ x ∈ (base π).ker, x^2 = 1 ∧ x ∈ Subgroup.center (bundle π)) ∧
    ∃ ws, ws.map (base π) = xs ∧
      readsMasks (base π) (kerEquiv π) (fun i => ⟨z i,hz i⟩) rs ws b := by
  have h (i : ι) := hp.project_of_map (hq i) hb (liftCode_ok rs (b i)) (hm i) (hz i)
  have hker (i : ι) := (h i).2.2.2
  have hne (i : ι) := (h i).2.1
  refine ⟨fun i => (h i).1, fun i => Extension.kernel_card (π i) (z i) (hker i) (hne i),
    fun i he => hne i (congrArg Subtype.val he), ?_, ker_central ?_, ?_⟩
  · intro i x
    exact ((hker i x).mp x.property).imp Subtype.ext Subtype.ext
  · intro i x hx
    rcases (hker i x).mp hx with rfl | rfl
    · exact ⟨one_pow _, Subgroup.one_mem _⟩
    · exact ⟨Extension.square (π i) (z i) (hker i) (hne i), (h i).2.2.1⟩
  · obtain ⟨ws,hw,_,hr⟩ := exists_residual hp hb hq hm hz
    exact ⟨ws,hw,hr⟩

end Fibre

end Gruppen2048.PC
