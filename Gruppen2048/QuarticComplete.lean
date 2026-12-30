module

public import Gruppen2048.QuarticShape
public import Gruppen2048.CubicDatum

/-! A finite parameter space for four layers of arbitrary dimensions.
The first three layers use the existing cubic labels. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth

open FactorModel

variable {G : Type} [Group G] {d e h k : ℕ}

abbrev Factors (p : Third.Label d e h) (k : ℕ) :=
  {f : Third.Label.GroupOf p → Third.Label.GroupOf p → V k //
    IsNormalizedCocycle f ∧ FullTop f}

abbrev Label (d e h k : ℕ) := Σ p : Third.Label d e h, Factors p k

namespace Label

abbrev GroupOf (p : Label d e h k) := Cover p.2.property.1

theorem shape (p : Label d e h k) : PC.HasShape (GroupOf p) [d,e,h,k] :=
  (shape_iff p.2.property.1 (p.1.1.over p.1.2) p.1.1.full).mpr p.2.property.2

theorem kernel (p : Label d e h k) :
    (projection p.2.property.1).ker = series (GroupOf p) 3 :=
  kernel_eq p.2.property.1 (p.1.1.over p.1.2) p.1.1.full p.2.property.2

theorem complete [Finite G] (hg : PC.HasShape G [d,e,h,k]) :
    ∃ p : Label d e h k, Nonempty (GroupOf p ≃* G) := by
  have hp : PC.HasShape (G ⧸ series G 3) [d,e,h] :=
    PC.HasShape.layer_parent (p := [d,e,h]) (k := k) hg
  obtain ⟨p,⟨b⟩⟩ := Third.Label.complete hp
  have ht := series_last_elementary (i := 3) (hg.series_eq_bot le_rfl)
  have hc : Nat.card (series G 3) = 2^k := (hg 3).trans (by simp)
  obtain ⟨a⟩ := elementary_iso ((vector_card k).trans hc.symm) vector_sq ht.2.2.2
  obtain ⟨f,hf,⟨i⟩⟩ := extension_exists _ ht.2.1 a b
  have hfull := (shape_iff hf (p.1.over p.2) p.1.full).mp (hg.iso i.symm)
  exact ⟨⟨p,⟨f,hf,hfull⟩⟩,⟨i⟩⟩

theorem finite : Finite (Label d e h k) := by infer_instance

end Label

theorem shape_iff_model [Finite G] :
    PC.HasShape G [d,e,h,k] ↔ ∃ p : Label d e h k, Nonempty (Label.GroupOf p ≃* G) :=
  ⟨Label.complete,fun ⟨p,⟨i⟩⟩ => (Label.shape p).iso i⟩

end Gruppen2048.Binary.Fourth
