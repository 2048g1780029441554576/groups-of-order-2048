module

public import Gruppen2048.QuarticFlatAction

/-! Fixed points are given by three independent linear systems, with
the zero map excluded from the middle system. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat

open Third Third.Interval Third.Pairing

variable {n m : ℕ} {ps : Places}

noncomputable def points (g : BasisChange n) (h : BasisChange 2) :=
  Nat.card (MulAction.fixedBy (Point n) (g,h))

theorem vector_card (h : BasisChange 2) :
    Nat.card {r : Vec 2 // h r = r} = 2 ^ probeNullity h (coefficients [true]) := by
  rw [← natCard_probe_ker]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro x
  rw [mem_probe_ker]
  simp only [coefficients,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    ite_true,probeFun_cons,probeFun_nil,map_zero,add_zero,one_smul]
  exact ⟨fun he => by rw [he,twice],fun he => (add_left_cancel (he.trans (twice x).symm))⟩

theorem fixed_card (g : BasisChange n) (h : BasisChange 2) :
    points g h = fixed g (1 : BasisChange 1) *
      ((Nat.card (homs h.toLinearMap g) - 1) * 2 ^ probeNullity h (coefficients [true])) := by
  classical
  have : Finite (Vec n →ₗ[F] Vec 2) :=
    Finite.of_injective (fun f : Vec n →ₗ[F] Vec 2 => (f : Vec n → Vec 2)) DFunLike.coe_injective
  let := Fintype.ofFinite (homs h.toLinearMap g)
  have he : Nat.card {x : homs h.toLinearMap g // x ≠ 0} =
      Nat.card (homs h.toLinearMap g) - 1 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,Fintype.card_subtype_eq,
      Nat.card_eq_fintype_card]
  rw [points,Nat.card_congr (fixedEquiv g h),Nat.card_prod,Nat.card_prod,vector_card,he]
  rfl

def countWords (n m : ℕ) (g s h : List ℕ) :=
  2 ^ (m - bitRank (system m s [1])) *
    ((2 ^ (n*2 - boundedRank ((n+1)*2) (rawWords 2 n h g 0)) - 1) * kernelSize 2 h [true])

theorem countWords_eq {g h : List ℕ} (hg : GoodMatrix n g) (hh : GoodMatrix 2 h)
    (hp : GoodPlaces n m ps)
    (hs : (substitute n ps g).length = m ∧ ∀ x ∈ substitute n ps g, x < 2 ^ m) :
    countWords n m g (substitute n ps g) h = points (decode n g) (decode 2 h) := by
  have he := decode_encodes hg
  have hz := decode_encodes hh
  have hr := Fold.raw_homs_card (LinearEquiv.refl F (Vec 2)) (decode 2 h).toLinearMap
    (decode n g) (fs := h) hz he
  rw [countWords,fixed_card,hr,kernelSize,hz.probeNumber_eq,scalar_eq hg hp hs]

end Gruppen2048.Binary.Fourth.Flat
