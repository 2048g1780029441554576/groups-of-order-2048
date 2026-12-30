module

public import Gruppen2048.CubicPlanePureCount
public import Gruppen2048.CubicPlaneMixedCount
public import Gruppen2048.CubicPlaneLineCount
public import Gruppen2048.CubicPlanePart
public import Gruppen2048.CubicPlaneProduct
public import Gruppen2048.CubicValidPair
public import Gruppen2048.CubicDualCheck

/-! Die Anzahlen der fixierten Linearformen und Geraden werden über
ihre Bitmuster ausgewertet. Für vertauschte Geraden wird das Quadrat
des Operators verwendet. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Plane

open Pairing
open scoped Classical

variable {d m : ℕ} {P : First d} {ps : Places} {gs : List ℕ}

theorem codeSum (d : ℕ) [Fintype (Covec d)] (w : ℕ → ℕ) :
    ((List.range (2^d)).map w).sum = ∑ l : Covec d, w (covecCode l) := by
  rw [← sum_range_list,← Fin.sum_univ_eq_sum_range]
  exact (Equiv.sum_comp (covecEquiv d) (fun i => w i.val)).symm

def squareBits (gs : List ℕ) := gs.map (applyBits gs)

theorem square_ok (hg : DualColumns P gs) : DualColumns (P*P) (squareBits gs) := by
  refine ⟨by rw [squareBits,List.length_map,hg.1],?_,?_⟩
  · intro x hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    exact applyBits_lt hg.2.1 _
  · intro i
    have hi : i.val < gs.length := by rw [hg.1]; exact i.isLt
    have hi' : i.val < (squareBits gs).length := by simpa [squareBits] using hi
    have hc := hg.2.2 i
    rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some] at hc
    unfold squareBits at hi' ⊢
    rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hi',Option.getD_some,
        List.getElem_map,hc,hg.apply,actLine_pull_mul]

def formsBits (d : ℕ) (gs : List ℕ) :=
  ((List.range (2^d)).map fun b => if b ≠ 0 ∧ applyBits gs b = b then 1 else 0).sum

def lineBits (d : ℕ) (gs : List ℕ) (l : ℕ) :=
  ((List.range (2^d)).map fun b => if validPair gs l b then 1 else 0).sum

theorem formsBits_eq (hg : DualColumns P gs) : formsBits d gs = fixedForms P := by
  let := Fintype.ofEquiv _ (covecEquiv d).symm
  rw [formsBits,codeSum,fixedForms_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [hg.apply,validPair_code_eq,ne_eq,validPair_code_zero]

theorem lineBits_eq (hg : DualColumns P gs) (l : Covec d) :
    lineBits d gs (covecCode l) = lineNumber P l := by
  let := Fintype.ofEquiv _ (covecEquiv d).symm
  rw [lineBits,codeSum,lineNumber,fixed_lines_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [validPair_iff hg.apply]

def insideBits (l g z : ℕ) := z == 0 || z == l || z == g || z == l ^^^ g

theorem inside_iff (l g z : Covec d) :
    insideBits (covecCode l) (covecCode g) (covecCode z) = true ↔
      z ∈ Submodule.span F ({l,g} : Set (Covec d)) := by
  simp only [insideBits,Bool.or_eq_true,beq_iff_eq,← covec_add,validPair_code_zero,validPair_code_eq,
    or_assoc]
  refine ⟨?_,planeChange_cases _ _ _⟩
  rintro (rfl | rfl | rfl | rfl)
  · exact Submodule.zero_mem _
  · exact planeBasis_mem_left _ _
  · exact planeBasis_mem_right _ _
  · exact Submodule.add_mem _ (planeBasis_mem_left _ _) (planeBasis_mem_right _ _)

def pureBits (d : ℕ) (gs : List ℕ) (l g : ℕ) :=
  if l ≠ 0 ∧ g ≠ 0 ∧ l ≠ g ∧ insideBits l g (applyBits gs l) = true ∧
    insideBits l g (applyBits gs g) = true then formsBits d gs else 0

def mixedBits (d : ℕ) (gs : List ℕ) (l g : ℕ) :=
  if l = g then 0 else
  if applyBits gs l = l ∧ applyBits gs g = g then lineBits d gs l * lineBits d gs g else
  if applyBits gs l = g ∧ applyBits gs g = l then lineBits d (squareBits gs) l else 0

theorem pureBits_eq (hg : DualColumns P gs) (l g : Covec d) :
    pureBits d gs (covecCode l) (covecCode g) = pureCount P l g := by
  rw [pure_count]
  simp only [pureBits,PureAdmissible,ne_eq,hg.apply,validPair_code_zero,validPair_code_eq,
    inside_iff,formsBits_eq hg]
  congr 1 <;> apply Subsingleton.elim

theorem mixedBits_eq (hg : DualColumns P gs) (l g : Covec d) :
    mixedBits d gs (covecCode l) (covecCode g) = mixedCount P l g := by
  rw [mixed_count]
  simp only [mixedBits,hg.apply,validPair_code_eq,lineBits_eq hg,lineBits_eq (square_ok hg)]

theorem weightBits_pure (hp : GoodPlaces d m ps) (hg : DualColumns P gs) (l g : Covec d) :
    weightBits m ps gs (pureWords d ps (covecCode l)) (pureWords d ps (covecCode g)) =
      mass P 0 l g := by
  apply weightBits_eq hp hg
  · rw [support_zero,pureWords_span hp]
  · rw [support_zero,pureWords_span hp]

end Gruppen2048.Binary.Third.Plane
