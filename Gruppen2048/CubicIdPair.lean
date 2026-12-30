module

public import Gruppen2048.CubicSumZero

/-! Die Identität fixiert jeden Linientensor. Für eine gegebene erste
Form l ≠ 0 sind die zweite Form b und b+l dieselbe Wahl. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.LineKey

open Gruppen2048.Binary.Third.Interval Pairing
open scoped Classical

variable {d : ℕ}

noncomputable def pick (l b : Covec d) (w : ℕ) :=
  if b ≠ 0 ∧ b ≠ l ∧ covecCode b ≤ covecCode (b+l) then w else 0

def formsOf (a : LineKey (1 : First d)) := (a.l,a.b)

theorem formsOf_inj : Function.Injective (formsOf (d := d)) := by
  rintro ⟨l,b,_,_,_,_,_⟩ ⟨l',b',_,_,_,_,_⟩ h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (l,b) = (l',b') from h)
  rfl

theorem sum_forms [Fintype (LineKey (1 : First d))] [Fintype (Covec d)]
    (w : Covec d → ℕ) :
    (∑ a : LineKey (1 : First d), w a.l) = ∑ l : Covec d, ∑ b : Covec d, pick l b (w l) := by
  let g (u : Covec d × Covec d) := pick u.1 u.2 (w u.1)
  have he : (∑ a : LineKey (1 : First d), w a.l) = ∑ u, g u := by
    refine Fintype.sum_of_injective formsOf formsOf_inj _ g ?_ ?_
    · rintro ⟨l,b⟩ h
      change pick l b (w l) = 0
      unfold pick
      refine ite_eq_right ?_
      rintro ⟨hn,hm,hl⟩
      exact h ⟨⟨l,b,hn,hm,hl,rfl,Or.inl rfl⟩,rfl⟩
    · intro a
      exact (ite_eq_left (And.intro a.nz (And.intro a.ne a.small))).symm
  exact he.trans (Fintype.sum_prod_type g)

theorem pair_double (l b : Covec d) (hl : l ≠ 0) (w : ℕ) :
    pick l b w + pick l (b+l) w + (if 0 = b then w else 0) + (if l = b then w else 0) = w := by
  have ha : b+l+l = b := by rw [add_assoc,filterDual_add_self,add_zero]
  have hb : b+l ≠ b := fun he => hl (add_left_cancel (he.trans (add_zero _).symm))
  by_cases h0 : b = 0
  · subst b
    simp [pick,hl]
  by_cases h1 : b = l
  · subst b
    simp [pick,filterDual_add_self,hl,Ne.symm hl]
  have h2 : b+l ≠ 0 := by
    intro he
    rw [he,zero_add] at ha
    exact h1 ha.symm
  have h3 : b+l ≠ l := fun he => h0 (add_right_cancel (he.trans (zero_add _).symm))
  have h4 : covecCode (b+l) ≠ covecCode b := fun h => hb (covecCode_inj h)
  simp only [pick,h0,h1,h2,h3,ha,ne_eq,not_false_eq_true,true_and,
    ite_eq_right (Ne.symm h0),ite_eq_right (Ne.symm h1),add_zero]
  rcases lt_or_gt_of_ne h4 with hh | hh
  · rw [ite_eq_right (not_le_of_gt hh),ite_eq_left hh.le,zero_add]
  · rw [ite_eq_left hh.le,ite_eq_right (not_le_of_gt hh),add_zero]

theorem sum_pick [Fintype (Covec d)] (l : Covec d) (hl : l ≠ 0) (w : ℕ) :
    (∑ b : Covec d, pick l b w) = ((2^d - 2) * w) / 2 := by
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun b _ => pair_double l b hl w)
  have he : (∑ b : Covec d, pick l (b+l) w) = ∑ b : Covec d, pick l b w :=
    Equiv.sum_comp (Equiv.addRight l) (fun b => pick l b w)
  have hn : Fintype.card (Covec d) = 2^d := (Fintype.card_congr (covecEquiv d)).trans (Fintype.card_fin _)
  simp only [Finset.sum_add_distrib,he,Fintype.sum_ite_eq,Finset.sum_const,
    Finset.card_univ,hn,smul_eq_mul] at hsum
  rw [Nat.sub_mul,two_mul]
  omega

end Gruppen2048.Binary.Third.LineKey
