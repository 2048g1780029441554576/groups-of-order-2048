module

public import Gruppen2048.QuarticFlatIncMark

/-! Select one of the two marks in every class and isolate the zero class. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Incidence

open Third Third.Pairing

variable {d : ℕ} {P : BasisChange d} (c : Character P)

def Preferred (C n : Covec d) := covecCode n ≤ covecCode (n+C)

abbrev Chosen (P : BasisChange d) (C : Covec d) := {t : Mark P C // Preferred C t.val}

abbrev Extra (P : BasisChange d) (C : Covec d) := {t : Chosen P C // t.val.val ≠ 0}

theorem preferred_turn (t : Mark P c.val) :
    Preferred c.val (turn t c.property.2).val ↔ ¬Preferred c.val t.val := by
  change covecCode (t.val+c.val) ≤ covecCode (t.val+c.val+c.val) ↔ ¬
    covecCode t.val ≤ covecCode (t.val+c.val)
  rw [add_assoc,lineMap_double,add_zero]
  have hn : covecCode t.val ≠ covecCode (t.val+c.val) := by
    intro he
    have hh := covecCode_inj he
    exact c.property.1 (add_left_cancel (hh.symm.trans (add_zero _).symm))
  omega

theorem marks_twice :
    tally (fun t : Mark P c.val => contribution P c.val t.val) =
      tally (fun t : Chosen P c.val => contribution P c.val t.val.val) * 2 := by
  let e : {t : Mark P c.val // ¬Preferred c.val t.val} ≃ Chosen P c.val := {
    toFun t := ⟨_,(preferred_turn c t.val).mpr t.property⟩
    invFun t := ⟨turn t.val c.property.2,fun h => (preferred_turn c t.val).mp h t.property⟩
    left_inv t := Subtype.ext (turn_turn t.val c.property.2)
    right_inv t := Subtype.ext (turn_turn t.val c.property.2) }
  rw [tally_split (fun t => Preferred c.val t.val),mul_two]
  exact congrArg (_ + ·) (tally_equiv e _ _ fun t => (contribution_add _ _ t.val.val).symm)

def emptyMark : Chosen P c.val :=
  ⟨⟨0,Or.inl (map_zero (Code.pulled P))⟩,show covecCode (0 : Covec d) ≤ covecCode (0+c.val)
    by rw [covec_zero]; exact Nat.zero_le _⟩

theorem chosen_ne (t : Chosen P c.val) : t.val.val ≠ c.val := by
  intro h
  have hp := t.property
  unfold Preferred at hp
  rw [h,lineMap_double,covec_zero] at hp
  exact c.property.1 ((validPair_code_zero _).mp (Nat.eq_zero_of_le_zero hp))

theorem chosen_sum :
    tally (fun t : Chosen P c.val => contribution P c.val t.val.val) =
      large P c.val + high P c.val 0 +
      tally (fun t : Extra P c.val => middle P c.val t.val.val.val + high P c.val t.val.val.val) := by
  rw [tally_split (fun t => t.val.val = 0)]
  congr 1
  · have hc : Nat.card {t : Chosen P c.val // t.val.val = 0} = 1 :=
      card_only _ (emptyMark c) fun _ =>
        ⟨fun h => Subtype.ext (Subtype.ext h),fun h => by rw [h]; rfl⟩
    have he (t : {t : Chosen P c.val // t.val.val = 0}) :
        contribution P c.val t.val.val.val = large P c.val + high P c.val 0 := by
      rw [t.property,contribution,ite_eq_left (show Blank c.val 0 from fun _ _ => rfl)]
    rw [tally_congr he,tally_const,hc,one_mul]
  apply tally_congr
  intro t
  rw [contribution,ite_eq_right (fun h => ((blank_iff c.property.1).mp h).elim
    t.property (chosen_ne c t.val))]

theorem char_total :
    tally (fun t : Mark P c.val => tally (fun J : Plane (drift P) =>
      upperSum c t J + lowerSum c t J)) =
    (large P c.val + high P c.val 0 +
      tally (fun t : Extra P c.val => middle P c.val t.val.val.val + high P c.val t.val.val.val)) * 8 := by
  rw [tally_congr (plane_total c),tally_mul,marks_twice c,chosen_sum c,mul_assoc]
  rfl

end Gruppen2048.Binary.Fourth.Flat.Incidence
