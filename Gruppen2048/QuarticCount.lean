module

public import Gruppen2048.QuarticGraded
public import Gruppen2048.PcShapeProfile

/-! Counting four-layer groups by the quotient of the finite parameter space. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth

open PC

variable {d e h k : ℕ}

theorem profile_four (hs : d+e+h+k = 11) (hd : 0 < d) (he : 0 < e)
    (hh : 0 < h) (hk : 0 < k) :
    profileCount [d,e,h,k] = Nat.card (Label.Types d e h k) := by
  let A := {x : T // profile x = [d,e,h,k]}
  have pos : ∀ i ∈ [d,e,h,k], 0 < i := by simp [hd,he,hh,hk]
  have hex (p : Label d e h k) :
      ∃ a : Law 2048, Nonempty (Gruppen2048.Carrier a ≃* Label.GroupOf p) := by
    have hc : Nat.card (Label.GroupOf p) = 2048 := by
      rw [shape_card (Label.shape p)]
      simp only [List.sum_cons,List.sum_nil,add_zero,← add_assoc,hs]
      rfl
    exact represented _ hc
  choose law iso using hex
  have key (p q : Label d e h k) : isoType (law p) = isoType (law q) ↔ Label.Related p q := by
    rw [isoType_eq_iff,← Label.iso_iff]
    exact ⟨fun ⟨i⟩ => ⟨((iso p).some.symm.trans i).trans (iso q).some⟩,
      fun ⟨i⟩ => ⟨((iso p).some.trans i).trans (iso q).some.symm⟩⟩
  let f : Label.Types d e h k → A :=
    Quotient.lift (fun p => ⟨isoType (law p),
      (shape_iff_profile _ _ pos).mp ((Label.shape p).iso (iso p).some.symm)⟩)
      (fun p q hp => Subtype.ext ((key p q).mpr hp))
  have hi : Function.Injective f := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro p q hh
    exact Quotient.sound ((key p q).mp (congrArg Subtype.val hh))
  have ho : Function.Surjective f := by
    rintro ⟨x,hx⟩
    obtain ⟨a,rfl⟩ := Quotient.exists_rep x
    have ha := (shape_iff_profile a _ pos).mpr hx
    have : Finite (Gruppen2048.Carrier a) := Nat.finite_of_card_ne_zero
      (by rw [shape_card ha]; exact pow_ne_zero _ (by decide))
    obtain ⟨p,⟨b⟩⟩ := Label.complete ha
    exact ⟨Quotient.mk _ p,Subtype.ext
      ((isoType_eq_iff (law p) a).mpr ⟨(iso p).some.trans b⟩)⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi,ho⟩)).symm

theorem profile_7211 : profileCount [7,2,1,1] = Nat.card (Label.Types 7 2 1 1) :=
  profile_four (by decide) (by decide) (by decide) (by decide) (by decide)

end Gruppen2048.Binary.Fourth
