module

public import Gruppen2048.QuarticFlatShape

/-! Exact reduction of the nonsquare portion of a profile to graded
isomorphism classes of the labels with zero top square map. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat

open PC

variable {d e : ℕ}

def rel (d e : ℕ) : Setoid (Rows d e) :=
  Setoid.comap Subtype.val (Label.rel d e 1 1)

abbrev Types (d e : ℕ) := Quotient (rel d e)

abbrev Target (d e : ℕ) := {t : T // profile t = [d,e,1,1] ∧ ¬ Chain.Squares t}

theorem count (hs : d+e+1+1 = 11) (hd : 0 < d) (he : 0 < e) :
    Nat.card (Target d e) = Nat.card (Types d e) := by
  have pos : ∀ i ∈ [d,e,1,1], 0 < i := by simp [hd,he]
  have hex (p : Rows d e) :
      ∃ a : Law 2048, Nonempty (Gruppen2048.Carrier a ≃* Label.GroupOf p.val) := by
    have hc : Nat.card (Label.GroupOf p.val) = 2048 := by
      rw [shape_card (Label.shape p.val)]
      simp only [List.sum_cons,List.sum_nil,add_zero,← add_assoc,hs]
      rfl
    exact represented _ hc
  choose law iso using hex
  have key (p q : Rows d e) :
      isoType (law p) = isoType (law q) ↔ Label.Related p.val q.val := by
    rw [isoType_eq_iff,← Label.iso_iff]
    exact ⟨fun ⟨i⟩ => ⟨((iso p).some.symm.trans i).trans (iso q).some⟩,
      fun ⟨i⟩ => ⟨((iso p).some.trans i).trans (iso q).some.symm⟩⟩
  have prop (p : Rows d e) : profile (isoType (law p)) = [d,e,1,1] ∧
      ¬ Chain.Squares (isoType (law p)) := by
    have ha := (Label.shape p.val).iso (iso p).some.symm
    exact ⟨(shape_iff_profile _ _ pos).mp ha,
      (elementary_iff _ ha).mp (((rows_iff _).mp p.property).map (iso p).some.symm)⟩
  let f : Types d e → Target d e :=
    Quotient.lift (fun p => ⟨isoType (law p),prop p⟩)
      (fun p q hp => Subtype.ext ((key p q).mpr hp))
  have hi : Function.Injective f := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro p q hh
    exact Quotient.sound ((key p q).mp (congrArg Subtype.val hh))
  have ho : Function.Surjective f := by
    rintro ⟨x,hx,hn⟩
    obtain ⟨a,rfl⟩ := Quotient.exists_rep x
    have ha := (shape_iff_profile a _ pos).mpr hx
    have : Finite (Gruppen2048.Carrier a) := Nat.finite_of_card_ne_zero
      (by rw [shape_card ha]; exact pow_ne_zero _ (by decide +kernel))
    obtain ⟨p,⟨b⟩⟩ := Label.complete ha
    let u : Rows d e := ⟨p,(rows_iff p).mpr (((elementary_iff _ ha).mpr hn).map b.symm)⟩
    exact ⟨Quotient.mk _ u,Subtype.ext
      ((isoType_eq_iff (law u) a).mpr ⟨(iso u).some.trans b⟩)⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi,ho⟩)).symm

theorem count_7211 : Nat.card (Target 7 2) = Nat.card (Types 7 2) :=
  count (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Gruppen2048.Binary.Fourth.Flat
