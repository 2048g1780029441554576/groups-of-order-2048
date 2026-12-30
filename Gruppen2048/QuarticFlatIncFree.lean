module

public import Gruppen2048.QuarticFlatIncLower

/-! For blank marks the extra row halves the weight precisely outside the image sum. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Incidence

open Third Third.Pairing

variable {d : ℕ} {P : BasisChange d} (c : Character P) (n : Mark P c.val) (J : Plane (drift P))

open scoped Classical

theorem room_span {V : Type} [AddCommGroup V] [Module F V] [Finite V]
    (U : Submodule F V) (q : V) :
    room (U ⊔ Submodule.span F {q}) * 2 = room U + test U q (room U) := by
  by_cases h : q ∈ U
  · rw [test,ite_eq_left h,sup_eq_left.mpr
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h)),mul_two]
  have ht : U < ⊤ := lt_top_iff_ne_top.mpr (fun e => h (by rw [e]; exact Submodule.mem_top))
  have hl := Submodule.finrank_lt_finrank_of_lt ht
  rw [finrank_top] at hl
  rw [test,ite_eq_right h,add_zero,room,room,Submodule.finrank_sup_span_singleton h,← pow_succ]
  congr 1
  omega

theorem free_row_sum (h : Blank c.val n.val) (U : Submodule F (Coeffs d)) :
    tally (fun q : Rows c.val n.val J => room (U ⊔ Submodule.span F {q.val})) * 2 =
      (Nat.card (Usable c.val J ⊤) + Nat.card (Usable c.val J U)) * room U := by
  rw [← tally_mul,tally_congr (fun q : Rows c.val n.val J => room_span U q.val),tally_add,
    tally_const,rows_card c n J (U := ⊤) (fun _ => iff_of_true (Or.inl h) Submodule.mem_top)]
  unfold test
  rw [tally_if (fun q : Rows c.val n.val J => q.val ∈ U) (fun _ => room U),tally_const,
    rows_inner c n J h,add_mul]

theorem free_sum (h : Blank c.val n.val) :
    lowerSum c n J * 2 =
      (degree J * Nat.card (Usable c.val J ⊤) +
        degree J * Nat.card (Usable c.val J (space P c.val))) * room (space P c.val) := by
  unfold lowerSum
  rw [tally_congr (free_weight c n J h),tally_prod]
  dsimp only
  rw [tally_const,fixed_floor c J,mul_assoc,free_row_sum c n J h,← mul_assoc,mul_add]

theorem free_total (h : Blank c.val n.val) : tally (lowerSum c n) = large P c.val * 4 := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by decide +kernel)
  rw [← tally_mul,tally_congr (free_sum c n · h),tally_mul,tally_add,mul_assoc (large P c.val),
    show (4 : ℕ)*2 = 8 from rfl,large_twice c,mul_comm]
  rfl

end Gruppen2048.Binary.Fourth.Flat.Incidence
