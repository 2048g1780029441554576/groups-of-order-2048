module

public import Gruppen2048.QuarticCount
public import Gruppen2048.QuarticFibrePlane
public import Gruppen2048.ChainTypes

/-! The flat part of the four-layer profile is characterized by the
vanishing of the top square map in the fourth-layer presentation. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat

open Third FactorModel

variable {d e : ℕ} {G H : Type} [Group G] [Group H]

def Elementary (G : Type) [Group G] := ∀ x ∈ series G 2, x ^ 2 = 1

theorem Elementary.map (h : Elementary G) (i : G ≃* H) : Elementary H := by
  intro x hx
  rw [← series_iso i 2] at hx
  obtain ⟨y,hy,rfl⟩ := Subgroup.mem_map.mp hx
  change i y ^ 2 = 1
  rw [← map_pow,h y hy,map_one]

theorem elementary_iff (a : Law 2048) (hs : PC.HasShape (Carrier a) [d,e,1,1]) :
    Elementary (Carrier a) ↔ ¬ Chain.Squares (isoType a) := by
  constructor
  · rintro h ⟨b,hb,x,hx,hn⟩
    obtain ⟨i⟩ := (isoType_eq_iff b a).mp hb
    exact hn (by rw [h.map i.symm x hx]; exact Subgroup.one_mem _)
  · intro hn x hx
    by_contra he
    apply hn
    refine ⟨a,rfl,x,hx,?_⟩
    rw [hs.series_eq_bot (show [d,e,1,1].length ≤ 4 from le_rfl),Subgroup.mem_bot]
    exact he

theorem square_iff {p : Fourth.Label d e 1 1} {r : Next p.1.1 1} (h : Reads p r) :
    Elementary (Label.GroupOf p) ↔ r.T = 0 := by
  let hf := p.2.property.1
  have hu := p.1.1.over p.1.2
  constructor
  · intro he
    apply LinearMap.ext
    intro z
    obtain ⟨x,hx,hq⟩ := lift_second hf hu p.1.1.full z
    have hh := he x hx
    rw [square_eq hf x z hq] at hh
    have ht : square p.2.val z = 1 :=
      inclusion_injective hf (hh.trans (map_one _).symm)
    rw [h.1,ht]
    rfl
  · intro ht x hx
    have hh := Subgroup.mem_map_of_mem (projection hf) hx
    rw [series_map _ (projection_surjective hf)] at hh
    obtain ⟨z,hz⟩ := Layers.Model.second_in_last hu _ hh
    have he := h.1 z
    rw [ht,LinearMap.zero_apply] at he
    rw [square_eq hf x z hz.symm,show square p.2.val z = 1 from
      Multiplicative.toAdd.injective he.symm,map_one]

abbrev Rows (d e : ℕ) := {p : Fourth.Label d e 1 1 // ∃ r, Reads p r ∧ r.T = 0}

theorem rows_iff (p : Fourth.Label d e 1 1) :
    (∃ r, Reads p r ∧ r.T = 0) ↔ Elementary (Label.GroupOf p) := by
  refine ⟨fun ⟨_,hr,ht⟩ => (square_iff hr).mpr ht,fun he => ?_⟩
  obtain ⟨r,hr⟩ := Label.reads p
  exact ⟨r,hr,(square_iff hr).mp he⟩

end Gruppen2048.Binary.Fourth.Flat
