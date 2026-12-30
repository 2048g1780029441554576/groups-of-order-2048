module

public import Gruppen2048.LayerSwitchPrefix

/-! Korrektur für zwei Ergänzungszeilen in 3431. Statt einer Liste
von Ebenen genügen die unbeschränkte Faser und vier lineare Schnitte. -/

@[expose] public section
namespace Gruppen2048.Binary.Fourth.Layer.Switch

open Third

variable {n : ℕ}

def independent (x y : Vec n) :=
  ∀ a b : F, a • x + b • y = 0 → a = 0 ∧ b = 0

theorem independent_iff (x y : Vec n) :
    independent x y ↔ x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y := by
  constructor
  · intro h
    refine ⟨fun hx => one_ne_zero (h 1 0 (by simp [hx])).1,
      fun hy => one_ne_zero (h 0 1 (by simp [hy])).2,?_⟩
    rintro rfl
    exact one_ne_zero (h 1 1 (by rw [one_smul,twice])).1
  · rintro ⟨hx,hy,hxy⟩ a b h
    rcases scalar_cases a with rfl|rfl <;> rcases scalar_cases b with rfl|rfl <;>
      simp only [one_smul,zero_smul,zero_add,add_zero] at h
    · exact ⟨rfl,rfl⟩
    · exact (hy h).elim
    · exact (hx h).elim
    · exact (hxy (add_right_cancel (h.trans (twice y).symm))).elim

variable {S : Type} [Fintype S]

private theorem card_sum (p : S → Prop) [DecidablePred p] :
    Nat.card {s // p s} = ∑ s, if p s then 1 else 0 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_boole,Nat.cast_id]

theorem plane_count (x y : S → Vec n) :
    Nat.card {s // independent (x s) (y s)} + Nat.card {s // x s = 0} +
      Nat.card {s // y s = 0} + Nat.card {s // x s = y s} =
    Nat.card S + 2 * Nat.card {s // x s = 0 ∧ y s = 0} := by
  classical
  have hc : Nat.card S = ∑ _s : S, (1 : ℕ) := by simp [Nat.card_eq_fintype_card]
  rw [card_sum,card_sum,card_sum,card_sum,hc,card_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hx : x s = 0
  · by_cases hy : y s = 0
    · simp [independent_iff,hx,hy]
    · simp [independent_iff,hx,hy,Ne.symm hy]
  by_cases hy : y s = 0
  · simp [independent_iff,hx,hy]
  by_cases he : x s = y s <;> simp [independent_iff,hx,hy,he]

#print axioms plane_count
end Gruppen2048.Binary.Fourth.Layer.Switch
