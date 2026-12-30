module

public import Gruppen2048.QuarticFlatWeight

/-! Quadratic corrections act on sheets and commute with changes of basis up to pullback. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Code

open Third Base

variable {d e : ℕ} {a : Base d e} {j : a.Q → a.Q → F}

def offset (q : Coeffs d) (x : Code d e) : Code d e :=
  correct x.law x.strong (Scalar.normal q)

theorem offset_over {x y : Code d e} {g : BasisChange d} (h : x.Over y g) (q : Coeffs d) :
    (offset q x).Over (offset (changeCoeffs g 1 q) y) g :=
  correct_transport x.law x.strong y.law y.strong h q

theorem change_trivial (q : Coeffs d) : changeCoeffs 1 1 q = q := by
  apply Scalar.ext
  intro x
  change toField (diag (changeColumns 1 1 q) x) = _
  rw [changeColumns_apply]; rfl

def shift (q : Coeffs d) : Sheets d e → Sheets d e :=
  Quotient.map (offset q) fun _ _ h => by
    have hu := offset_over (g := 1) h q
    rw [change_trivial] at hu
    exact hu

theorem shift_apply (q : Coeffs d) (x : Code d e) : shift q (sheet x) = sheet (offset q x) := rfl

theorem shift_zero (u : Sheets d e) : shift 0 u = u := by
  obtain ⟨⟨a,j,h,hn⟩,rfl⟩ := Quotient.exists_rep u
  change sheet (offset 0 ⟨a,j,h,hn⟩) = sheet ⟨a,j,h,hn⟩
  apply congrArg sheet
  have he : (fun x y : a.Q => j x y + Scalar.form 0 x.2 y.2) = j := by
    funext x y
    simp [Scalar.form,bil]
  simp only [offset,correct,he]

theorem shift_add (q r : Coeffs d) (u : Sheets d e) :
    shift (q+r) u = shift q (shift r u) := by
  obtain ⟨⟨a,j,h,hn⟩,rfl⟩ := Quotient.exists_rep u
  change sheet (offset (q+r) ⟨a,j,h,hn⟩) = sheet (offset q (offset r ⟨a,j,h,hn⟩))
  apply congrArg sheet
  have he : (fun x y : a.Q => j x y + Scalar.form (q+r) x.2 y.2) =
      fun x y : a.Q => j x y + Scalar.form r x.2 y.2 + Scalar.form q x.2 y.2 := by
    funext x y
    simp only [Scalar.form,bil,Pi.add_apply,smul_add,Finset.sum_add_distrib,map_add]; abel
  simp only [offset,correct,he]

theorem shift_move (q : Coeffs d) (u : Sheets d e) (g : BasisChange d) :
    g • shift q u = shift (changeCoeffs g 1 q) (g • u) := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep u
  obtain ⟨y,h⟩ := transport x g
  change g • shift q (sheet x) = shift (changeCoeffs g 1 q) (g • sheet x)
  have he : g • sheet x = sheet y := move_iff.mpr h
  rw [he,shift_apply,shift_apply]
  exact move_iff.mpr (offset_over h q)

def coarse (d e : ℕ) : Setoid (Sheets d e) where
  r x y := ∃ q, shift q x = y
  iseqv := {
    refl := fun x => ⟨0,shift_zero x⟩
    symm := by
      rintro x _ ⟨q,rfl⟩
      exact ⟨-q,by rw [← shift_add,neg_add_cancel,shift_zero]⟩
    trans := by
      rintro x _ _ ⟨q,rfl⟩ ⟨r,rfl⟩
      exact ⟨r+q,shift_add r q _⟩ }

abbrev Strata (d e : ℕ) := Quotient (coarse d e)

def stratum (u : Sheets d e) : Strata d e := Quotient.mk _ u

theorem stratum_eq {u v : Sheets d e} : stratum u = stratum v ↔ ∃ q, shift q u = v :=
  Quotient.eq

end Gruppen2048.Binary.Fourth.Flat.Code
