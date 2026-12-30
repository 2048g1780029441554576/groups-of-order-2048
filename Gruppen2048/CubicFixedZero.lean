module

public import Gruppen2048.CubicPlanePack

/-! Hat die Matrix keinen nichttrivialen Fixvektor, so gibt es weder
feste Linien noch feste Tensoren vom Rang zwei. Beim Vertauschen
zweier verschiedener Trägerformen wäre ihre Summe ein Fixvektor. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Plane

open Pairing

variable {d : ℕ} {P : First d} {xs : List ℕ}

theorem no_fixed_form (hx : Encodes P xs) (hr : boundedRank d (deltaWords d xs) = d)
    (l : Covec d) (hl : pullForm P l = l) : l = 0 := by
  let C := LinearEquiv.refl F (Vec d)
  have he : Represents C P.toLinearMap xs := ⟨hx.1,hx.2.1,hx.2.2⟩
  have ht : LinearMap.range (P.toLinearMap - LinearMap.id) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← deltaWords_span he,← vectors_rank,hr,Module.finrank_pi,Fintype.card_fin]
  refine LinearMap.ext fun v => ?_
  obtain ⟨x,rfl⟩ := LinearMap.mem_range.mp (ht.ge (Submodule.mem_top (x := v)))
  have h : l (P.symm (P x)) = l (P x) := DFunLike.congr_fun hl (P x)
  rw [P.symm_apply_apply] at h
  change l (P x - x) = 0
  rw [map_sub,h,sub_self]

theorem line_zero {e : ℕ} (he : 0 < e)
    (h : ∀ l, pullForm P l = l → l = 0) : Intrinsic.lineSum he P = 0 := by
  have : IsEmpty (LineKey P) := by
    refine ⟨fun a => a.nz (h a.b ?_)⟩
    rcases a.stable with h'|h'
    · exact h'
    · rw [h',h a.l a.fixed,add_zero]
  simp [Intrinsic.lineSum]

theorem amount_zero_of_no_fixed (h : ∀ l, pullForm P l = l → l = 0)
    (l g : Covec d) : amount P l g = 0 := by
  have hf : fixedForms P = 0 := by
    have : IsEmpty {b : Covec d // b ≠ 0 ∧ pullForm P b = b} :=
      ⟨fun b => b.property.1 (h b.val b.property.2)⟩
    exact Nat.card_of_isEmpty
  have hm : mixedCount P l g = 0 := by
    rw [mixed_count]
    split
    · rfl
    next hn =>
      split
      · next he => exact (hn ((h l he.1).trans (h g he.2).symm)).elim
      split
      · next he =>
        have hs : pullForm P (l-g) = l-g := by
          have heq : pullForm P (l-g) = pullForm P l - pullForm P g := rfl
          rw [heq,he.1,he.2,deltaWords_sub_eq_add,deltaWords_sub_eq_add,add_comm]
        exact (hn (sub_eq_zero.mp (h _ hs))).elim
      · rfl
  simp [amount,pure_count,hf,hm]

theorem higher_zero (h : ∀ l, pullForm P l = l → l = 0) :
    Intrinsic.higherSum 2 P = 0 := by
  let := Fintype.ofEquiv _ (covecEquiv d).symm
  have ha := higher_pairs P
  simp only [amount_zero_of_no_fixed h,Finset.sum_const_zero] at ha
  omega

theorem both_zero (hx : GoodMatrix d xs) (hr : boundedRank d (deltaWords d xs) = d) :
    Intrinsic.lineSum (e := 2) (by decide) (decode d xs) = 0 ∧
    Intrinsic.higherSum 2 (decode d xs) = 0 :=
  ⟨line_zero _ (no_fixed_form (decode_encodes hx) hr),
    higher_zero (no_fixed_form (decode_encodes hx) hr)⟩

end Gruppen2048.Binary.Third.Plane
