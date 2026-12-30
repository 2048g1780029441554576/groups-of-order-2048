module

public import Gruppen2048.QuarticFlatIncTerms

/-! Character, plane and mark data for stable packets. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Incidence

open Third Third.Pairing

variable {d : ℕ} {P : BasisChange d} {C n : Covec d} {J : Plane (drift P)}
    {p q : Coeffs d}

abbrev Character (P : BasisChange d) := {C : Covec d // C ≠ 0 ∧ pullForm P C = C}

abbrev Mark (P : BasisChange d) (C : Covec d) :=
  {n : Covec d // pullForm P n = n ∨ pullForm P n = n + C}

def Blank (C n : Covec d) := ∀ v, C v = 0 → n v = 0

def baseOf (C : Covec d) (h : C ≠ 0) : Base d 0 := ⟨⟨0,linearIndependent_empty_type⟩,C,h⟩

theorem blank_iff (h : C ≠ 0) : Blank C n ↔ n = 0 ∨ n = C := by
  simpa only [Blank,baseOf,zero_add,LinearMap.zero_apply] using Base.Pattern.restriction_eq (baseOf C h) n 0

theorem nonblank (h : ¬Blank C n) : ∃ v, C v = 0 ∧ n v = 1 := by
  unfold Blank at h
  push Not at h
  obtain ⟨v,hv,hn⟩ := h
  exact ⟨_,hv,(scalar_cases _).resolve_left hn⟩

theorem prod_inj (h : C ≠ 0) : Function.Injective (pureLinear C) := (baseOf C h).pure_inj

theorem vanish (h : C ≠ 0) : (∀ x, C x = 0 → Scalar.value q x = 0) ↔ q ∈ products C :=
  Scalar.vanish_iff (baseOf C h) q

theorem line_ok (h : C ≠ 0) (hq : q ∈ lines C n) :
    ∃ t : Covec d, ∀ x, C x = 0 → Scalar.value q x = t x*t x + n x*t x := by
  obtain ⟨u,hu,_,⟨t,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hq
  refine ⟨t,fun x hx => ?_⟩
  rw [Scalar.add,(vanish h).mpr hu x hx,zero_add]
  change Scalar.value (pureLinear t t + pureLinear n t) x = _
  rw [Scalar.add,Scalar.pure,Scalar.pure]

abbrev floorSpace (C : Covec d) (J : Plane (drift P)) := J.val.map (pureLinear C)

theorem floor_le (C : Covec d) (J : Plane (drift P)) : floorSpace C J ≤ products C := by
  rintro _ ⟨v,_,rfl⟩
  exact ⟨v,rfl⟩

theorem floor_card (h : C ≠ 0) (J : Plane (drift P)) : Nat.card (floorSpace C J) = 4 := by
  rw [← Nat.card_congr (Submodule.equivMapOfInjective _ (prod_inj h) J.val).toEquiv]
  exact plane_card J

theorem drift_eq (P : BasisChange d) (x : Covec d) : drift P x = pullForm P x - x := rfl

theorem shift_eq (P : BasisChange d) (q : Coeffs d) : shift P q = changeCoeffs P 1 q - q := rfl

theorem shift_zero : shift P q = 0 ↔ changeCoeffs P 1 q = q := sub_eq_zero

theorem plane_stable (J : Plane (drift P)) : ∀ l ∈ J.val, pullForm P l ∈ J.val := by
  intro l hl
  have h := J.val.add_mem (J.property.2 l hl) hl
  rwa [drift_eq,sub_add_cancel] at h

theorem shift_product (h : pullForm P C = C) (l : Covec d) :
    shift P (pureLinear C l) = pureLinear C (drift P l) := by
  rw [drift_eq,map_sub,shift_eq]
  change changeColumns P 1 (productCol C l) - _ = _
  rw [change_productCol,h]
  rfl

theorem shift_floor (h : pullForm P C = C) (hq : q ∈ floorSpace C J) :
    shift P q ∈ floorSpace C J := by
  obtain ⟨l,hl,rfl⟩ := hq
  exact ⟨_,J.property.2 l hl,(shift_product h l).symm⟩

end Gruppen2048.Binary.Fourth.Flat.Incidence
