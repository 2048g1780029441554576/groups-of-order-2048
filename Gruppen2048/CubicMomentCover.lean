module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Vollständigkeit einer Vertreterliste aus einer Massengleichheit. Es
genügen untere Schranken der Bahnlängen, also obere Schranken der
Stabilisatoren. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Moment

theorem orbit_cover {G X I : Type} [Group G] [MulAction G X] [Finite G] [Finite X] [Fintype I]
    (w : X → ℕ) (hw : ∀ (g : G) x, w (g • x) = w x) (r : I → X) (c : I → ℕ)
    (hsep : ∀ i j (g : G), g • r i = r j → i = j)
    (hc : ∀ i, c i * Nat.card (MulAction.stabilizer G (r i)) ≤ Nat.card G)
    (hsum : ∑ᶠ x, w x ≤ ∑ i, c i * w (r i)) (x : X) (hx : w x ≠ 0) :
    ∃ (i : I) (g : G), g • r i = x := by
  classical
  let : Fintype X := Fintype.ofFinite X
  rw [finsum_eq_sum_of_fintype] at hsum
  by_contra hn
  push Not at hn
  let O : I → Finset X := fun i => Finset.univ.filter fun y => y ∈ MulAction.orbit G (r i)
  have hO (i : I) (y : X) : y ∈ O i ↔ ∃ g : G, g • r i = y := by
    simp only [O,Finset.mem_filter,Finset.mem_univ,true_and]
    exact Iff.rfl
  have hcard (i : I) : c i ≤ (O i).card := by
    have h1 : Nat.card (MulAction.orbit G (r i)) * Nat.card (MulAction.stabilizer G (r i)) =
        Nat.card G := by
      rw [← Nat.card_prod]
      exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G (r i))
    have h2 : Nat.card (MulAction.orbit G (r i)) = (O i).card := by
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    have h3 : 0 < Nat.card (MulAction.stabilizer G (r i)) := Nat.card_pos
    rw [← h2]
    exact Nat.le_of_mul_le_mul_right ((hc i).trans_eq h1.symm) h3
  have hle : ∑ i, c i * w (r i) ≤ ∑ y ∈ Finset.univ.biUnion O, w y := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_le_sum fun i _ => ?_
      have he : ∑ y ∈ O i, w y = (O i).card * w (r i) := by
        rw [Finset.sum_const_nat]
        intro y hy
        obtain ⟨g,rfl⟩ := (hO i y).mp hy
        exact hw g _
      rw [he]
      exact Nat.mul_le_mul_right _ (hcard i)
    · intro i _ j _ hij
      refine Finset.disjoint_left.mpr fun y hi hj => hij ?_
      obtain ⟨g,rfl⟩ := (hO i y).mp hi
      obtain ⟨k,hk⟩ := (hO j _).mp hj
      exact hsep i j (k⁻¹*g) (by rw [mul_smul,← hk,inv_smul_smul])
  have hx' : x ∉ Finset.univ.biUnion O := by
    rw [Finset.mem_biUnion]
    rintro ⟨i,_,hi⟩
    obtain ⟨g,hg⟩ := (hO i x).mp hi
    exact hn i g hg
  have hlt : ∑ y ∈ Finset.univ.biUnion O, w y < ∑ y, w y :=
    Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ x) hx'
      (Nat.pos_of_ne_zero hx) (fun _ _ _ => Nat.zero_le _)
  exact (hlt.trans_le (hsum.trans hle)).false

end Gruppen2048.Binary.Third.Moment
