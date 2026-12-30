module

public import Gruppen2048.QuarticFlatKeys

/-! Replace all group-theoretic fixed points by a weighted sum over stable linear data. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Code

open Third Base

variable {d : ℕ} {g : BasisChange d}

abbrev StableData (g : BasisChange d) :=
  {z : Σ a : Base d 3, Pattern a // ∃ B, z.2.Stable g B}

namespace StableData

noncomputable def place (z : StableData g) : Occupied g :=
  ⟨z.val.2.key,(z.val.2.key_hit g).mpr z.property⟩

theorem place_iff (z w : StableData g) :
    z.place = w.place ↔ ∃ B, Pattern.Correspond z.val.2 w.val.2 1 B :=
  Subtype.ext_iff.trans Pattern.key_eq

theorem place_onto (g : BasisChange d) : Function.Surjective (place (g := g)) := by
  intro c
  let x := sample c
  have he : x.shape3.key = c.val :=
    (Pattern.key_realizes x.shape3_realizes).trans (sample_at c)
  have hs : ∃ B, x.shape3.Stable g B := (x.shape3.key_hit g).mp (he.symm ▸ c.property)
  exact ⟨⟨⟨x.a,x.shape3⟩,hs⟩,Subtype.ext he⟩

def same (g : BasisChange d) : Setoid (StableData g) where
  r z w := ∃ B, Pattern.Correspond z.val.2 w.val.2 1 B
  iseqv := {
    refl := fun z => (place_iff z z).mp rfl
    symm := fun {z w} h => (place_iff w z).mp ((place_iff z w).mpr h).symm
    trans := fun {z w v} h k => (place_iff z v).mp
      (((place_iff z w).mpr h).trans ((place_iff w v).mpr k)) }

noncomputable def fixed (z : StableData g) :
    {u : FixedSheets g // locate u = z.place} ≃ z.val.2.Fixed g where
  toFun u := ⟨⟨u.val.val,(z.val.2.key_iff _).mp (congrArg Subtype.val u.property.symm)⟩,
    u.val.property⟩
  invFun v := ⟨⟨v.val.val,v.property⟩,Subtype.ext
    (((z.val.2.key_iff _).mpr v.val.property).symm)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem contribution (z : StableData g) :
    Nat.card {u : FixedSheets g // locate u = z.place} = z.val.2.weight g := by
  obtain ⟨B,hB⟩ := z.property
  exact (Nat.card_congr z.fixed).trans (hB.count rfl)

end StableData

abbrev Models (g : BasisChange d) := Quotient (StableData.same g)

noncomputable def modelsEquiv (g : BasisChange d) : Models g ≃ Occupied g := by
  let f : Models g → Occupied g := Quotient.lift StableData.place
    (fun z w h => (StableData.place_iff z w).mpr h)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro z w h
    exact Quotient.sound ((StableData.place_iff z w).mp h)
  · intro c
    obtain ⟨z,rfl⟩ := StableData.place_onto g c
    exact ⟨Quotient.mk _ z,rfl⟩

instance finiteModels (g : BasisChange d) : Finite (Models g) :=
  Finite.of_equiv _ (modelsEquiv g).symm

noncomputable def modelWeight (z : Models g) := z.out.val.2.weight g

theorem points_models (g : BasisChange d) [Fintype (Models g)] :
    points 3 g = ∑ z : Models g, modelWeight z := by
  refine card_total_reps (locate (g := g)) (modelsEquiv g) (modelsEquiv g).bijective _ ?_
  intro z
  have he : (modelsEquiv g) z = z.out.place :=
    congrArg (modelsEquiv g) (Quotient.out_eq z).symm
  rw [he]
  exact z.out.contribution

theorem points_reps (g : BasisChange d) {I : Type} [Fintype I] (p : I → StableData g)
    (hi : ∀ i j B, Pattern.Correspond (p i).val.2 (p j).val.2 1 B → i = j)
    (hs : ∀ z : StableData g, ∃ i B, Pattern.Correspond (p i).val.2 z.val.2 1 B) :
    points 3 g = ∑ i : I, (p i).val.2.weight g := by
  refine card_total_reps (locate (g := g)) (fun i => (p i).place) ⟨?_,?_⟩ _
    (fun i => (p i).contribution)
  · intro i j h
    obtain ⟨B,hB⟩ := (StableData.place_iff _ _).mp h
    exact hi i j B hB
  · intro c
    obtain ⟨z,rfl⟩ := StableData.place_onto g c
    obtain ⟨i,B,hB⟩ := hs z
    exact ⟨i,(StableData.place_iff _ _).mpr ⟨B,hB⟩⟩

end Gruppen2048.Binary.Fourth.Flat.Code
