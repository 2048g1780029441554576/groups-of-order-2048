module

public import Gruppen2048.CubicShape

/-! Umkehrung des Schichtsatzes: Hat das Modell die geforderte Schichtfolge,
so erzeugen die Quadrate und die Wirkung bereits die ganze letzte Schicht. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Layers.Model

open scoped commutatorElement

variable {M : Type} [AddCommGroup M] {d e h : ℕ} {L : Layers M e h}
    {B : ActionData d e h} {t : Vec d → Vec d → M} {s : Family d e}

/-- Das Bild einer Untergruppe der letzten Schicht im Modell. -/
def lastSub (u : L.Law B t) (H : AddSubgroup (Vec h)) : Subgroup (Model u) where
  carrier := {g | ∃ z ∈ H, lastElt u z = g}
  one_mem' := by
    refine ⟨0,H.zero_mem,?_⟩
    change kernelElt u (L.inc 0) = 1
    rw [map_zero,kernel_zero]
  mul_mem' {a b} ha hb := by
    obtain ⟨x,hx,rfl⟩ := ha
    obtain ⟨y,hy,rfl⟩ := hb
    refine ⟨x+y,H.add_mem hx hy,?_⟩
    change kernelElt u (L.inc (x+y)) = kernelElt u (L.inc x) * kernelElt u (L.inc y)
    rw [map_add,kernel_add]
  inv_mem' {a} ha := by
    obtain ⟨x,hx,rfl⟩ := ha
    refine ⟨-x,H.neg_mem hx,?_⟩
    change kernelElt u (L.inc (-x)) = (kernelElt u (L.inc x))⁻¹
    rw [map_neg,kernel_neg]

theorem mem_lastSub (u : L.Law B t) (H : AddSubgroup (Vec h)) (g : Model u) :
    g ∈ lastSub u H ↔ ∃ z ∈ H, lastElt u z = g := Iff.rfl

/-- Das zweite Reihenglied liegt stets im Bild der von den Quadraten und
der Wirkung erzeugten Untergruppe, auch ohne Voraussetzung an den Quotienten. -/
theorem second_le (u : L.Law B t) :
    series (Model u) 2 ≤
      lastSub u (AddSubgroup.closure (Set.range L.square ∪ {z | ∃ x w, B x w = z})) := by
  change series (Model u) (1+1) ≤ _
  rw [series_succ,Subgroup.commutator_comm]
  refine sup_le ((Subgroup.closure_le _).mpr ?_) (Subgroup.commutator_le.mpr ?_)
  · -- Quadrate von Kernelementen
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨a,rfl⟩ := first_in_kernel u g hg
    exact (mem_lastSub u _ _).mpr ⟨L.square (L.proj a),
      AddSubgroup.subset_closure (Or.inl ⟨L.proj a,rfl⟩),(kernel_square u a).symm⟩
  · -- Kommutatoren mit Kernelementen
    intro g _ k hk
    obtain ⟨a,rfl⟩ := first_in_kernel u k hk
    exact (mem_lastSub u _ _).mpr ⟨B g.val.1 (L.proj a),
      AddSubgroup.subset_closure (Or.inr ⟨g.val.1,L.proj a,rfl⟩),(kernel_comm u a g).symm⟩

/-- Umkehrung von `shape`: Die Schichtfolge erzwingt das volle Bild. -/
theorem full_of_shape {u : L.Law B t} (hg : PC.HasShape (Model u) [d,e,h]) :
    Full L.square B := by
  have hc : Nat.card (series (Model u) 2) = 2^h := (hg 2).trans (by simp)
  have hv : Nat.card (Vec h) = 2^h := carrier_card_vec h
  have : Finite (Vec h) := Nat.finite_of_card_ne_zero (by
    rw [hv]
    exact pow_ne_zero h two_ne_zero)
  have hx : ∀ g : series (Model u) 2,
      ∃ z ∈ AddSubgroup.closure (Set.range L.square ∪ {z | ∃ x w, B x w = z}),
        lastElt u z = g.val :=
    fun g => (mem_lastSub u _ _).mp (second_le u g.property)
  choose f hf he using hx
  have hi : Function.Injective f := fun a b hab =>
    Subtype.ext ((he a).symm.trans ((congrArg (lastElt u) hab).trans (he b)))
  -- Gleiche endliche Mächtigkeit macht die injektive Auswahl surjektiv.
  have hs : Function.Surjective f :=
    ((Nat.bijective_iff_injective_and_card f).mpr ⟨hi,hc.trans hv.symm⟩).surjective
  change AddSubgroup.closure (Set.range L.square ∪ {z | ∃ x w, B x w = z}) = ⊤
  apply top_unique
  intro z _
  obtain ⟨g,rfl⟩ := hs z
  exact hf g

/-- Über einer festen Familie ist die Schichtfolge gleichwertig zum vollen Bild. -/
theorem shape_iff {u : L.Law B t} (hu : Over u s) :
    PC.HasShape (Model u) [d,e,h] ↔ Full L.square B :=
  ⟨fun hg => full_of_shape hg,fun hf => shape hu hf⟩

/-- Realisierbarkeit der Schichtfolge ohne vorausgesetztes volles Bild. -/
theorem exists_shape_iff (s : Family d e) (S : Vec e →ₗ[F] Vec h) (B : ActionData d e h) :
    (∃ t, ∃ u : (standardLayers S).Law B t, Layers.Over u s ∧
      PC.HasShape (Layers.Model u) [d,e,h]) ↔ Compatible s S B ∧ Full S B := by
  constructor
  · intro hm
    obtain ⟨t,u,hu,hg⟩ := hm
    have hf := full_of_shape (L := standardLayers S) (B := B) (t := t) (u := u) hg
    rw [standardLayers_square] at hf
    exact ⟨(exists_model_iff s S B hf).mp ⟨t,u,hu,hg⟩,hf⟩
  · rintro ⟨hc,hf⟩
    exact (exists_model_iff s S B hf).mpr hc

end Gruppen2048.Binary.Third.Layers.Model
