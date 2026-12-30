module

public import Gruppen2048.QuarticFlatContra
public import Gruppen2048.QuarticFlatTotal
public import Gruppen2048.QuarticFlatProfiles

/-! Burnside reduction to fixed-point counts in the dual convention of the word tables. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat

open Third Third.Pairing

namespace Code

variable {d : ℕ}

theorem dual_weight (e : ℕ) {xs : List (BasisChange d × ℕ)} (hx : ClassList xs) :
    (xs.map (fun p => p.2 * points e ((contra d).symm p.1))).sum =
      Nat.card (Classes d e) * frames d d := by
  let := bases d
  let f := fun g => points e ((contra d).symm g)
  have hc (x y) (h : IsConj x y) : f x = f y := by
    obtain ⟨k,rfl⟩ := isConj_iff.mp h
    apply points_conj
    apply isConj_iff.mpr
    exact ⟨(contra d).symm k,by rw [map_mul,map_mul,map_inv]⟩
  rw [← hx.sum_eq f hc,← weighted_eq e hx,weighted,← hx.sum_eq _ (points_conj e)]
  exact Equiv.sum_comp (contra d).symm.toEquiv (points e)

theorem table (e : ℕ) {ms : List (List ℕ)} {ws : List ℕ}
    (hx : ClassList (representatives d ms ws)) (hg : ∀ g ∈ ms, GoodMatrix d g)
    (w : List ℕ → ℕ) (h : ∀ (P : BasisChange d) g, g ∈ ms → DualColumns P g → points e P = w g) :
    ((ms.zip ws).map (fun p => p.2 * w p.1)).sum =
      Nat.card (Classes d e) * frames d d := by
  rw [← dual_weight e hx,representatives,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  have hm := (List.of_mem_zip hp).1
  exact congrArg (p.2 * ·) (h _ _ hm (dual_columns (decode_encodes (hg _ hm)))).symm

end Code

def Incidence.Correct6 : Prop :=
  ∀ (P : BasisChange 6) g, g ∈ matrices6 → DualColumns P g →
    Code.points 3 P = Incidence.mass 6 21 places6 g

theorem classes_of_incidence (h : Incidence.Correct6) : Nat.card (Code.Classes 6 3) = 248484 := by
  have he := Code.table 3 reps6 matrices_good6 (Incidence.mass 6 21 places6) h
  rw [Incidence.words6,show frames 6 6 = 20158709760 by decide +kernel] at he
  omega

theorem target_of_incidence (h : Incidence.Correct6) : Nat.card (Target 6 3) = 248484 :=
  (Code.target (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (classes_of_incidence h)

theorem profile_of_incidence (h : Incidence.Correct6)
    (cyclic : Nat.card (Chain.FallTypes 0 6 2) = 308402729) :
    profileCount [6,3,1,1] = 308651213 := profile_6311 (classes_of_incidence h) cyclic

end Gruppen2048.Binary.Fourth.Flat
