module

public import Gruppen2048.QuarticFlatSeries

/-! Every point of the orbit problem produces an actual group of the
flat profile. No orbit completeness assumption enters the construction. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Point

open Third PC

variable {n : ℕ} (a : Point n) (b : Vec 2)

noncomputable def firstEquiv : (Vec 2 × F × F) ≃ a.layer b 1 where
  toFun x := ⟨a.elt b x.1 x.2.1 x.2.2,_,_,_,rfl,by omega,by omega⟩
  invFun x := (x.val.fst.w,x.val.fst.z,x.val.fst.t)
  left_inv _ := rfl
  right_inv x := by
    obtain ⟨x,⟨w,z,t,rfl,_,_⟩⟩ := x
    rfl

noncomputable def secondEquiv : (F × F) ≃ a.layer b 2 where
  toFun x := ⟨a.elt b 0 x.1 x.2,_,_,_,rfl,fun _ => rfl,by omega⟩
  invFun x := (x.val.fst.z,x.val.fst.t)
  left_inv _ := rfl
  right_inv x := by
    obtain ⟨x,⟨w,z,t,rfl,hw,_⟩⟩ := x
    apply Subtype.ext
    obtain rfl := hw le_rfl
    rfl

noncomputable def thirdEquiv : F ≃ a.layer b 3 where
  toFun t := ⟨a.elt b 0 0 t,_,_,_,rfl,fun _ => rfl,fun _ => rfl⟩
  invFun x := x.val.fst.t
  left_inv _ := rfl
  right_inv x := by
    obtain ⟨x,⟨w,z,t,rfl,hw,hz⟩⟩ := x
    apply Subtype.ext
    obtain rfl := hw (by decide +kernel)
    obtain rfl := hz le_rfl
    rfl

theorem shape (hs : a.Spans b) : PC.HasShape (a.GroupOf b) [n+1,2,1,1] := by
  intro i
  match i with
  | 0 =>
    rw [series_zero,Subgroup.card_top,a.card]
    simp only [List.drop_zero,List.sum_cons,List.sum_nil,add_zero,← add_assoc]
  | 1 =>
    rw [a.first_eq b hs,← Nat.card_congr (a.firstEquiv b),Nat.card_prod,Nat.card_prod,
      carrier_card_vec,Nat.card_zmod]
    rfl
  | 2 =>
    rw [a.second_eq b hs,← Nat.card_congr (a.secondEquiv b),Nat.card_prod,Nat.card_zmod]
    rfl
  | 3 =>
    rw [a.third_eq b hs,← Nat.card_congr (a.thirdEquiv b),Nat.card_zmod]
    rfl
  | j+4 => simp [series_stays (Nat.le_add_left 4 j) (a.fourth b)]

theorem realizes (a : Point 6) : ∃ (b : Vec 2) (l : Law 2048), a.Spans b ∧
    Nonempty (a.GroupOf b ≃* Gruppen2048.Carrier l) ∧ profile (isoType l) = [7,2,1,1] ∧
    ¬ Chain.Squares (isoType l) := by
  obtain ⟨b,hb⟩ := a.spans_exists
  obtain ⟨l,⟨i⟩⟩ := represented (a.GroupOf b) (by rw [a.card])
  have he := (a.shape b hb).iso i.symm
  exact ⟨b,l,hb,⟨i.symm⟩,(shape_iff_profile _ _ (by simp)).mp he,
    (elementary_iff _ he).mp ((a.elementary b).map i.symm)⟩

end Gruppen2048.Binary.Fourth.Flat.Point
