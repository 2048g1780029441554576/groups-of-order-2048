module

public import Gruppen2048.AffineFlat

/-!
# Unterscheidung der affinen Endfälle

Die normierten Differenzen zwischen Null- und Einsstellen sind auf einem
affinen Schnitt +1, −1 oder 0. Nur bei zwei nichtkonstanten Schnitten
muss zusätzlich die Gleichheit der linearen Teile geprüft werden.
-/

@[expose] public section

namespace Gruppen2048.Binary.AffineScalar.Sheets

open ScalarLower (sign)
variable {n : ℕ}

private theorem bal_zero (n : ℕ) :
    balance (fun _ : Vec n => (0 : F)) = Fintype.card (Vec n) := by
  simp [balance, sign]

private theorem bal_one (n : ℕ) :
    balance (fun _ : Vec n => (1 : F)) = -(Fintype.card (Vec n) : ℤ) := by
  simp [balance, sign]

private theorem bal_nonzero {l : Form n} (hl : l ≠ 0) : balance l = 0 := by
  obtain ⟨v,hv⟩ := onto hl 1
  have hh : ∀ a : F, sign (a+1) = -sign a := by decide
  have h := Equiv.sum_comp (Equiv.addRight v) (fun y => sign (l y))
  have j : -balance l = balance l := by
    simpa [balance, hv, hh, Finset.sum_neg_distrib] using h
  omega

private def mark : Fin 7 → ℤ × ℤ × Bool
  | 0 => (1,1,true)
  | 1 => (1,-1,true)
  | 2 => (-1,-1,true)
  | 3 => (1,0,false)
  | 4 => (-1,0,false)
  | 5 => (0,0,true)
  | 6 => (0,0,false)

private theorem mark_inj : ∀ i j : Fin 7, ((mark i).2.2 = true ↔ (mark j).2.2 = true) →
    (((mark i).1 = (mark j).1 ∧ (mark i).2.1 = (mark j).2.1) ∨
     ((mark i).1 = (mark j).2.1 ∧ (mark i).2.1 = (mark j).1)) → i = j := by decide

private theorem model_mark (i : Fin 7) (h : i.val < flatCount n) :
    ((model n i).Agree ↔ (mark i).2.2 = true) ∧
     balance ((model n i).f 0) = (Fintype.card (Vec n) : ℤ) * (mark i).1 ∧
     balance ((model n i).f 1) = (Fintype.card (Vec n) : ℤ) * (mark i).2.1 := by
  have h0 : 3 ≤ i.val → 0 < n := by unfold flatCount at h; split_ifs at h <;> omega
  have h1 : 6 ≤ i.val → 1 < n := by unfold flatCount at h; split_ifs at h <;> omega
  fin_cases i
  · simp [model, mark, pair_agree, bal_zero]
  · simp [model, mark, pair_agree, bal_zero, bal_one]
  · simp [model, mark, pair_agree, bal_one]
  · have hc := coord_ne (h0 (by decide))
    simp [model, mark, pair_agree, Ne.symm hc, bal_zero, bal_nonzero hc]
  · have hc := coord_ne (h0 (by decide))
    simp [model, mark, pair_agree, Ne.symm hc, bal_one, bal_nonzero hc]
  · have hc := coord_ne (h0 (by decide))
    simp [model, mark, pair_agree, bal_nonzero hc]
  · have hc := coord_ne (h0 (by decide))
    have hc' := coord_ne (h1 (by decide))
    simp [model, mark, pair_agree, coords_ne (h1 (by decide)), bal_nonzero hc, bal_nonzero hc']

theorem model_distinct (i j : Fin 7) (hi : i.val < flatCount n) (hj : j.val < flatCount n)
    (h : Same (model n i) (model n j)) : i = j := by
  obtain ⟨_,ha,a,hb⟩ := h
  obtain ⟨hi,ui,vi⟩ := model_mark i hi
  obtain ⟨hj,uj,vj⟩ := model_mark j hj
  apply mark_inj i j (hi.symm.trans (ha.trans hj))
  have hp : (Fintype.card (Vec n) : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h0 := hb 0
  have h1 := hb 1
  rcases bit a with rfl | rfl
  · rw [add_zero, ui, uj] at h0
    rw [add_zero, vi, vj] at h1
    exact .inl ⟨mul_left_cancel₀ hp h0, mul_left_cancel₀ hp h1⟩
  · rw [zero_add, ui, vj] at h0
    rw [twice, vi, uj] at h1
    exact .inr ⟨mul_left_cancel₀ hp h0, mul_left_cancel₀ hp h1⟩

def flatRep (i : Fin (flatCount n)) := model n (i.castLE (flatCount_le n))

theorem flatRep_flat (i : Fin (flatCount n)) : (flatRep i).Flat := model_flat _

theorem flatRep_cover (p : Sheets (Vec n)) (hp : p.Flat) :
    ∃ i : Fin (flatCount n), Rel p (flatRep i) := by
  obtain ⟨i,hi,hu⟩ := flat_cover p hp
  exact ⟨⟨i.val,hi⟩, hu⟩

theorem flatRep_distinct (i j : Fin (flatCount n)) (h : Same (flatRep i) (flatRep j)) :
    i = j := by
  apply Fin.castLE_injective (flatCount_le n)
  exact model_distinct _ _ i.isLt j.isLt h

end Gruppen2048.Binary.AffineScalar.Sheets
