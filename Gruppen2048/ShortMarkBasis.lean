module
public import Gruppen2048.ShortMarkModule

/-! Die H²-Koordinaten beider Module. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortMark
open Gruppen2048.Fifth.Sym ShortNextForms
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
variable {s : Bool}

def triple (a b c : ZMod 4) : ℕ → ZMod 4
  | 0 => a
  | 1 => b
  | _ => c
def eval3 (s : Bool) (a b c : ZMod 4) : V s :=
  a.val • (basisV s).g 0 + b.val • (basisV s).g 1 + c.val • (basisV s).g 2
theorem pr_eq (s : Bool) (x : ℕ → ZMod 4) :
    (basisV s).pr x = eval3 s (x 0) (x 1) (x 2) := by
  simp only [Md.pr,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  rfl

theorem basis_ok (s : Bool) : (basisV s).Ok where
  four := fourV
  ker := by
    intro x
    rw [pr_eq,show (∀ p < 3, wt ((basisV s).md p) * x p = 0) ↔
      wt ((basisV s).md 0) * x 0 = 0 ∧ wt ((basisV s).md 1) * x 1 = 0 ∧
        wt ((basisV s).md 2) * x 2 = 0 from by
          refine ⟨fun h => ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide)⟩,?_⟩
          rintro ⟨h,k,l⟩ p hp
          interval_cases p <;> assumption]
    generalize x 0 = a, x 1 = b, x 2 = c
    revert a b c
    cases s <;> decide +kernel
  onto := by
    have H : ∀ t : Bool, ∀ u : V t, ∃ a b c : ZMod 4, eval3 t a b c = u := by decide +kernel
    intro u
    obtain ⟨a,b,c,h⟩ := H s u
    refine ⟨triple a b c,?_⟩
    rw [pr_eq]
    exact h

def px (s : Bool) : ℕ := if s then 0 else 1
def py (s : Bool) : ℕ := if s then 1 else 2
theorem reads_x (s : Bool) : Reads (basisV s) (fstV s) (px s) := by
  refine ⟨by cases s <;> decide +kernel,fun x => ?_⟩
  rw [pr_eq]
  cases s <;> simp only [px,ite_false,ite_true,Bool.false_eq_true] <;>
    generalize x 0 = a, x 1 = b, x 2 = c <;> revert a b c <;> decide +kernel
theorem reads_y (s : Bool) : Reads (basisV s) (sndV s) (py s) := by
  refine ⟨by cases s <;> decide +kernel,fun x => ?_⟩
  rw [pr_eq]
  cases s <;> simp only [py,ite_false,ite_true,Bool.false_eq_true] <;>
    generalize x 0 = a, x 1 = b, x 2 = c <;> revert a b c <;> decide +kernel

#print axioms basis_ok
#print axioms reads_x
#print axioms reads_y
end Gruppen2048.Fifth.ShortMark
