module

public import Gruppen2048.CubicWideMinimalSeparate
public import Gruppen2048.CubicWideWitnessTables5

/-! Locally certified lists can be merged using disjoint signature
intervals. Large solution spaces are isolated for a separate count. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Minimal

open Pairing Witness

def large (x : Entry) := Nat.blt 6 x.row.dim

def preliminary (T : Tables) (x : Entry) :=
  if large x then checkRow 5 15 4 T x.row else Entry.valid 5 4 15 places5 T x

def Apart (x y : Entry) : Prop :=
  x.row.sig = y.row.sig →
    ∀ P : First 5, movedSpace P (rowSpan places_good5 x.row) ≠ rowSpan places_good5 y.row

def separated (tests : List (Bool × List ℕ)) (x y : Entry) : Bool :=
  !(Nat.beq x.row.sig y.row.sig) || tests.any (rejects 5 x.row y.row)

structure Roster (L : List Entry) (a b : ℕ) : Prop where
  rows : L.all (preliminary tables5) = true
  sep : L.Pairwise Apart
  range : ∀ x ∈ L, a ≤ x.row.sig ∧ x.row.sig ≤ b

variable {L R : List Entry} {a b c u : ℕ}

theorem prelim_row {x : Entry} (h : preliminary tables5 x = true) :
    checkRow 5 15 4 (tables 5 places5) x.row = true := by
  rw [tables5_eq]
  unfold preliminary at h
  split at h
  · exact h
  · simp only [Entry.valid,Bool.and_eq_true] at h
    exact h.1.1.1

theorem Roster.local_check (tests : List (Bool × List ℕ))
    (hv : L.all (preliminary tables5) = true)
    (hs : L.Pairwise fun x y => separated tests x y = true)
    (hr : L.all (fun x => Nat.ble a x.row.sig && Nat.ble x.row.sig b) = true) :
    Roster L a b := by
  refine ⟨hv,?_,by simpa only [List.all_eq_true,Bool.and_eq_true,Nat.ble_eq] using hr⟩
  rw [List.pairwise_iff_get] at hs ⊢
  intro i j hij he
  have hh := hs i j hij
  rw [separated,he,show Nat.beq (L.get j).row.sig (L.get j).row.sig = true from
    Nat.beq_eq.mpr rfl,Bool.not_true,Bool.false_or] at hh
  obtain ⟨v,_,h⟩ := List.any_eq_true.mp hh
  exact rejects_sound places_good5 (by decide)
    (prelim_row (List.all_eq_true.mp hv _ (L.get_mem i)))
    (prelim_row (List.all_eq_true.mp hv _ (L.get_mem j))) h

theorem Roster.join (hl : Roster L a b) (hr : Roster R c u) (hlt : b < c)
    (hab : a ≤ b) (hcu : c ≤ u) : Roster (L++R) a u := by
  constructor
  · rw [List.all_append,hl.rows,hr.rows]; rfl
  · rw [List.pairwise_append]
    refine ⟨hl.sep,hr.sep,?_⟩
    intro x hx y hy he
    exact False.elim (((hl.range x hx).2.trans_lt (hlt.trans_le (hr.range y hy).1)).ne he)
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · have hh := hl.range x hx
      omega
    · have hh := hr.range x hx
      omega

theorem Roster.distinct (hl : Roster L a b) : Distinct places_good5 L := by
  intro i j he P hP
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (List.pairwise_iff_get.mp hl.sep i j hij he P hP)
  · exact hij
  · refine False.elim (List.pairwise_iff_get.mp hl.sep j i hij he.symm P⁻¹ ?_)
    rw [← hP,← movedSpace_mul,inv_mul_cancel,movedSpace_one]

theorem Roster.checked (hl : Roster L a b)
    (hx : (L.filter large).all (Entry.valid 5 4 15 places5 tables5) = true) :
    L.all (Entry.valid 5 4 15 places5 (tables 5 places5)) = true := by
  rw [tables5_eq,List.all_eq_true]
  intro x hm
  by_cases hh : large x = true
  · exact List.all_eq_true.mp hx x (List.mem_filter.mpr ⟨hm,hh⟩)
  · simpa only [preliminary,ite_eq_right hh] using List.all_eq_true.mp hl.rows x hm

#print axioms Roster.distinct
#print axioms Roster.local_check
#print axioms Roster.checked

end Gruppen2048.Binary.Third.Wide.Minimal
