module

public import Gruppen2048.PcSquares

/-!
# Die letzte Schicht der Größe vier anhand der Quadrate erkennen

Bei einem Lift mit Kern der Ordnung zwei bildet sich P₁ auf die letzte
Schicht der Elterngruppe ab. Daher hat P₁ die Ordnung zwei oder vier.
Im Fall P₂ = 1 hat jedes Quadrat selbst Quadrat eins. Liegen höchstens
zwei verschiedene Quadrate vor, erzeugen sie höchstens zwei Elemente.
-/

@[expose] public section

namespace Gruppen2048.PC

namespace SquareShape

variable {G H : Type} [Group G] [Group H]

private theorem upper [Finite G] :
    Nat.card {g : G // ∃ y : G, y ^ 2 = g} ≤ Nat.card (series G 1) := by
  let f : {g : G // ∃ y : G, y ^ 2 = g} → series G 1 := fun g => ⟨g.val,by
    obtain ⟨y,hy⟩ := g.property
    rw [← hy]
    exact pow_mem_series y 1⟩
  exact Nat.card_le_card_of_injective f (fun _ _ h => Subtype.ext (congrArg (fun x : series G 1 => x.val) h))

private theorem lower [Finite G] (hend : series G 2 = ⊥)
    (h4 : Nat.card (series G 1) = 4) :
    3 ≤ Nat.card {g : G // ∃ y : G, y ^ 2 = g} := by
  let S := {g : G // ∃ y : G, y ^ 2 = g}
  let a : S := ⟨1,1,one_pow _⟩
  have : Nonempty S := ⟨a⟩
  have hpos : 0 < Nat.card S := Nat.card_pos
  change 3 ≤ Nat.card S
  by_contra h
  have hsmall : ∃ b : S, ∀ u : S, u = a ∨ u = b := by
    rcases (show Nat.card S = 1 ∨ Nat.card S = 2 by omega) with h1 | h2
    · exact ⟨a,fun u => Or.inl ((Nat.card_eq_one_iff_unique.mp h1).1.elim u a)⟩
    · obtain ⟨b,_,hb⟩ := (Nat.card_eq_two_iff' a).mp h2
      exact ⟨b,fun u => or_iff_not_imp_left.mpr (hb u)⟩
  obtain ⟨b,hb⟩ := hsmall
  have hs : b.val ∈ series G 1 := by
    obtain ⟨y,hy⟩ := b.property
    rw [← hy]
    exact pow_mem_series y 1
  have hle : series G 1 ≤ Subgroup.zpowers b.val := by
    rw [series_one_eq]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨y,rfl⟩
    rcases hb ⟨y ^ 2,y,rfl⟩ with e | e
    · have he : y ^ 2 = 1 := congrArg Subtype.val e
      rw [he]
      exact Subgroup.one_mem _
    · have he : y ^ 2 = b.val := congrArg Subtype.val e
      rw [he]
      exact Subgroup.mem_zpowers _
  have hh := Subgroup.card_le_of_le hle
  rw [h4,Nat.card_zpowers] at hh
  have h2 := orderOf_le_of_pow_eq_one (by decide : 0 < 2)
    (((series_succ_eq_bot_iff 1).mp hend).1 _ hs)
  omega

private theorem four [Finite G] (π : G →* H) (hπ : Function.Surjective π)
    (hk : Nat.card π.ker = 2) (hh : Nat.card (series H 1) = 2)
    (hl : 3 ≤ Nat.card (series G 1)) : Nat.card (series G 1) = 4 := by
  let f := π.comp (series G 1).subtype
  have hr : f.range = series H 1 := by
    unfold f
    rw [MonoidHom.range_comp,Subgroup.range_subtype,series_map π hπ]
  have hle : f.ker.map (series G 1).subtype ≤ π.ker := by
    rintro _ ⟨v,hv,rfl⟩
    exact hv
  have h2 := Subgroup.card_le_of_le hle
  rw [Subgroup.card_map_of_injective (series G 1).subtype_injective,hk] at h2
  have hm := Subgroup.card_ker_mul_card_range f
  rw [hr,hh] at hm
  omega

end SquareShape

open SquareShape

theorem Presents.shape_two_iff {G H : Type} [Group G] [Group H]
    {rs : Code} {xs : List G} {p : ℕ} (hp : Presents rs xs) (hb : Bounded rs)
    (hh : HasShape H [p,1]) (π : G →* H) (hπ : Function.Surjective π)
    (hk : Nat.card π.ker = 2) :
    HasShape G [p,2] ↔ series G 2 = ⊥ ∧ 3 ≤ numSquares rs := by
  have : Finite G := Finite.of_equiv _ hp.indexEquiv
  rw [numSquares_card hp hb]
  constructor
  · intro hg
    have hend : series G 2 = ⊥ := hg.series_eq_bot (by simp)
    exact ⟨hend,lower hend (hg 1)⟩
  · rintro ⟨hend,h3⟩
    rintro (_|_|i)
    · have hH : Nat.card H = 2 ^ (p+1) := by
        have h := hh 0
        rw [series_zero,Subgroup.card_top] at h
        exact h
      rw [series_zero,Subgroup.card_top,← Subgroup.card_ker_mul_card_range π,
        MonoidHom.range_eq_top.mpr hπ,Subgroup.card_top,hk,hH]
      exact (pow_succ' 2 (p+1)).symm
    · exact four π hπ hk (hh 1) (h3.trans upper)
    · rw [series_stays (by omega) hend,Subgroup.card_bot,
        sum_drop_of_length_le [p,2] _ (by simp),pow_zero]

end Gruppen2048.PC
