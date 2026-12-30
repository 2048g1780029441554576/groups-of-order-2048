module

public import Gruppen2048.CubicDatum
public import Gruppen2048.PcShapeProfile

/-! Die tatsächliche Anzahl der Isomorphietypen ist die Mächtigkeit
eines endlichen Quotienten von dreischichtigen Daten. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

open PC

variable {d e h : ℕ}

theorem shaped_three :
    Nat.card (ShapedTypes (2^(d+e+h)) [d,e,h]) = Nat.card (Label.Types d e h) := by
  have hex (p : Label d e h) :
      ∃ a : Law (2^(d+e+h)), Nonempty (Gruppen2048.Carrier a ≃* Label.GroupOf p) := by
    have hc : Nat.card (Label.GroupOf p) = 2^(d+e+h) := by
      rw [shape_card (Label.shape p)]
      simp [add_assoc]
    have : Finite (Label.GroupOf p) := Nat.finite_of_card_ne_zero
      (by rw [hc]; exact pow_ne_zero _ (by decide))
    exact represented _ hc
  choose law iso using hex
  have key (p q : Label d e h) : isoType (law p) = isoType (law q) ↔ Label.Related p q := by
    rw [isoType_eq_iff,← Label.iso_iff]
    exact ⟨fun ⟨i⟩ => ⟨((iso p).some.symm.trans i).trans (iso q).some⟩,
      fun ⟨i⟩ => ⟨((iso p).some.trans i).trans (iso q).some.symm⟩⟩
  let f : Label.Types d e h → ShapedTypes (2^(d+e+h)) [d,e,h] :=
    Quotient.lift (fun p => ⟨isoType (law p),law p,rfl,(Label.shape p).iso (iso p).some.symm⟩)
      (fun p q hp => Subtype.ext ((key p q).mpr hp))
  have hi : Function.Injective f := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro p q hh
    exact Quotient.sound ((key p q).mp (congrArg Subtype.val hh))
  have hs : Function.Surjective f := by
    rintro ⟨_,a,rfl,ha⟩
    have : Finite (Gruppen2048.Carrier a) := Nat.finite_of_card_ne_zero
      (by rw [shape_card ha]; exact pow_ne_zero _ (by decide))
    obtain ⟨p,⟨b⟩⟩ := Label.complete ha
    exact ⟨Quotient.mk _ p,Subtype.ext
      ((isoType_eq_iff (law p) a).mpr ⟨(iso p).some.trans b⟩)⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).symm

theorem profile_three (hs : d+e+h = 11) (hd : 0 < d) (he : 0 < e) (hh : 0 < h) :
    profileCount [d,e,h] = Nat.card (Label.Types d e h) := by
  have hp : ∀ x ∈ [d,e,h], 0 < x := by simp [hd,he,hh]
  have hcard := shaped_three (d := d) (e := e) (h := h)
  rw [hs] at hcard
  refine Eq.trans ?_ hcard
  have eq : {t : T // profile t = [d,e,h]} = ShapedTypes 2048 [d,e,h] := by
    unfold ShapedTypes
    congr 1
    funext x
    apply propext
    constructor
    · intro hx
      obtain ⟨a,rfl⟩ := Quotient.exists_rep x
      exact ⟨a,rfl,(shape_iff_profile a _ hp).mpr hx⟩
    · rintro ⟨a,rfl,ha⟩
      exact (shape_iff_profile a _ hp).mp ha
  exact congrArg Nat.card eq

end Gruppen2048.Binary.Third
