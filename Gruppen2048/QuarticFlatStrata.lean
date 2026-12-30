module

public import Gruppen2048.QuarticFlatOffsets
public import Gruppen2048.CubicFiberSum

/-! Partition the fixed sheets into disjoint fibres. Each occupied stratum contributes a quotient weight. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Code

open Third Base

variable {d : ℕ}

noncomputable def shape3 (x : Code d 3) : x.a.Pattern :=
  (single_three x.law x.strong).some.pattern x.strong

theorem shape3_realizes (x : Code d 3) : x.shape3.Realizes x.j :=
  ⟨x.law,fun _ => rfl,(single_three x.law x.strong).some.mark⟩

theorem fibre_iff (x : Code d 3) (v : Sheets d 3) :
    (∃ j, ∃ hj : x.shape3.Realizes j, sheet ⟨x.a,j,hj.1,hj.strong⟩ = v) ↔
      stratum (sheet x) = stratum v := by
  rw [stratum_eq]
  constructor
  · intro hv
    obtain ⟨q,hq⟩ := Pattern.point_onto rfl x.shape3_realizes ⟨v,hv⟩
    exact ⟨q,congrArg Subtype.val hq⟩
  rintro ⟨q,rfl⟩
  exact (Pattern.point x.shape3_realizes q).property

noncomputable abbrev FixedSheets (g : BasisChange d) := MulAction.fixedBy (Sheets d 3) g

noncomputable abbrev Occupied (g : BasisChange d) :=
  Set.range (fun u : FixedSheets g => stratum u.val)

noncomputable def locate {g : BasisChange d} (u : FixedSheets g) : Occupied g :=
  ⟨stratum u.val,u,rfl⟩

noncomputable def sample {g : BasisChange d} (c : Occupied g) : Code d 3 :=
  Quotient.out c.property.choose.val

theorem sample_eq {g : BasisChange d} (c : Occupied g) :
    sheet (sample c) = c.property.choose.val := Quotient.out_eq _

theorem sample_at {g : BasisChange d} (c : Occupied g) :
    stratum (sheet (sample c)) = c.val := by rw [sample_eq]; exact c.property.choose_spec

noncomputable def fixed_equiv {g : BasisChange d} (c : Occupied g) :
    {u : FixedSheets g // locate u = c} ≃ (sample c).shape3.Fixed g where
  toFun u := ⟨⟨u.val.val,(fibre_iff _ _).mpr
    ((sample_at c).trans (congrArg Subtype.val u.property.symm))⟩,u.val.property⟩
  invFun v := ⟨⟨v.val.val,v.property⟩,Subtype.ext
    (((fibre_iff _ _).mp v.val.property).symm.trans (sample_at c))⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem points_sum (g : BasisChange d) [Fintype (Occupied g)] :
    points 3 g = ∑ c : Occupied g, (sample c).shape3.weight g := by
  rw [points,card_total_fibers (locate (g := g))]
  apply Finset.sum_congr rfl
  intro c _
  rw [Nat.card_congr (fixed_equiv c)]
  have he : locate c.property.choose = c := Subtype.ext c.property.choose_spec
  exact Pattern.fixed_card _ _ rfl ⟨fixed_equiv c ⟨_,he⟩⟩

end Gruppen2048.Binary.Fourth.Flat.Code
