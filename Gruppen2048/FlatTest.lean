module

public import Gruppen2048.FlatGrowth
public import Gruppen2048.QuarticMarked

/-! Die echten zentralen Erweiterungen sind genau eine affine Faser
auf dem Raum der Kozykel. Es reicht eine einzelne Diagonalstelle. -/

@[expose] public section

namespace Gruppen2048.Flat

open PC Binary FactorModel Chain

variable {G H : Type} [Group G] [Group H] {d e h : ℕ}

structure Shape (G : Type) [Group G] (d e h : ℕ) : Prop where
  size : HasShape G (layers d e h)
  skip : Skip G 2

theorem Shape.iso (hg : Shape G d e h) (i : G ≃* H) : Shape H d e h :=
  ⟨hg.size.iso i,hg.skip.map i.toMonoidHom i.surjective⟩

theorem Shape.parent [Finite G] (hg : Shape G d e (h+1)) :
    Shape (G ⧸ series G (layers d e h).length) d e h := by
  have hc := hg.size
  rw [layers_step] at hc
  exact ⟨hc.parent,hg.skip.map _ (QuotientGroup.mk'_surjective _)⟩

theorem Shape.ker_eq [Finite G] (hg : Shape G d e (h+1)) (hh : Shape H d e h)
    (π : G →* H) (hπ : Function.Surjective π) (hk : Nat.card π.ker = 2) :
    π.ker = series G (h+4) := by
  have hc := hg.size
  rw [layers_step] at hc
  rw [← layers_length (d := d) (e := e)]
  exact hc.ker_eq hh.size π hπ hk

def Test (H : Type) [Group H] (h : ℕ) (u : H) : Prop :=
  u ∈ series H (h+2) ∧ u ∉ series H (h+3)

variable [Finite H]

theorem Shape.test (hh : Shape H d e h) : ∃ u, Test H h u :=
  Set.not_subset.mp (layer_line hh.size (by omega : 2 ≤ h+2) (by omega)).strict

theorem Shape.square [Finite G] (hh : Shape H d e h) (π : G →* H)
    (hπ : Function.Surjective π) (hk : Nat.card π.ker = 2)
    {u : H} (hu : Test H h u) {x : G} (hx : x ∈ series G (h+2)) (he : π x = u) :
    Shape G d e (h+1) ↔ x^2 ≠ 1 := by
  have ht := hh.skip.later (by omega : 2 ≤ h+2) _ hu.1
  rw [hh.size.series_eq_bot (by simp : (layers d e h).length ≤ h+2+2)] at ht
  have hm : x^2 ∈ π.ker := by
    rw [MonoidHom.mem_ker,map_pow,he]
    exact ht
  constructor
  · intro hg hz
    have hu' := (hg.skip.square_iff (layer_line hg.size le_rfl (by omega)) (by omega : 2 ≤ h+2)
      (layer_line hg.size (by omega) (by omega)) (layer_line hg.size (by omega) (by omega)) hx).mp
      (by rw [hz]; exact one_mem _)
    apply hu.2
    rw [← he,← series_map π hπ]
    exact Subgroup.mem_map_of_mem π hu'
  · intro hn
    have h3 : π.ker ≤ series G 3 := by
      have hh' : x^2 ∈ series G 3 := series_antitone (by omega : 3 ≤ h+2+1) (sq_mem hx)
      have hn' : (⟨x^2,hm⟩ : π.ker) ≠ 1 := fun k => hn (congrArg Subtype.val k)
      obtain ⟨z,_,hz⟩ := (Nat.card_eq_two_iff' (1 : π.ker)).mp hk
      intro y hy
      by_cases h : y = 1
      · rw [h]; exact one_mem _
      · have heq : y = x^2 := congrArg Subtype.val
          ((hz ⟨y,hy⟩ (fun k => h (congrArg Subtype.val k))).trans (hz _ hn').symm)
        exact heq.symm ▸ hh'
    have hdeep := kernel_deep h3 (hh.size.iso (QuotientGroup.quotientKerEquivOfSurjective π hπ).symm)
    refine ⟨?_,hh.skip.pull π hπ (hdeep.trans (series_antitone (by omega)))⟩
    rw [layers_step,hh.size.lift_iff π hπ hk,layers_length]
    exact fun hb => hn (Subgroup.mem_bot.mp (hb ▸ hdeep hm))

variable {f : H → H → V 1}

omit [Finite H] in
theorem diagonal (hf : IsNormalizedCocycle f) {x : Model hf} (h : x.q ^ 2 = 1) :
    x ^ 2 = 1 ↔ f x.q x.q = 1 := by
  rw [sq,Model.ext_iff,mul_k,mul_q,one_k,one_q,← sq,← sq,vector_sq,one_mul,h,eq_self_iff_true,and_true]

theorem Shape.diagonal_iff (hh : Shape H d e h) (hf : IsNormalizedCocycle f)
    {u : H} (hu : Test H h u) : Shape (Model hf) d e (h+1) ↔ f u u ≠ 1 := by
  have hk : Nat.card (projection hf).ker = 2 := (card_ker hf).trans (vector_card 1)
  have he := hu.1
  rw [← series_map (projection hf) (projection_surjective hf)] at he
  obtain ⟨x,hx,he⟩ := he
  have ht := hh.skip.later (by omega : 2 ≤ h+2) _ hu.1
  rw [hh.size.series_eq_bot (by simp : (layers d e h).length ≤ h+2+2)] at ht
  have hq : x.q = u := he
  rw [hh.square _ (projection_surjective hf) hk hu hx he,ne_eq,ne_eq,
    diagonal hf (x := x) (by rw [hq];exact ht),hq]

end Gruppen2048.Flat
