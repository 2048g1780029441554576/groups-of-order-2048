module
public import Gruppen2048.FlatLChecks

@[expose] public section
namespace Gruppen2048.Flat.L

set_option maxHeartbeats 80000000
set_option Elab.async false
set_option maxRecDepth 8192

variable {i : I}


def pred (a : K i) : K i := elt (a.x.val - (if a.x.val < 32 then if a.x.val < 8 then 1 else 8 else 32))

def last (a : K i) : Fin 3 := if a.x.val < 32 then if a.x.val < 8 then 0 else 1 else 2

theorem shrink : ∀ i, ∀ a : K i, a = 1 ∨
    ((pred a).x < a.x ∧ pred a * gen (last a) = a) := by decide +kernel

theorem ind {P : K i → Prop} (h : P 1)
    (step : ∀ a, P a → ∀ k, P (a * gen k)) (x : K i) : P x := by
  induction x using WellFounded.induction (measure (fun a : K i => a.x.val)).wf with
  | h x ih =>
    rcases shrink i x with he|⟨hl,he⟩
    · exact he.symm ▸ h
    · exact he ▸ step (pred x) (ih _ hl) (last x)

theorem basic : ∀ i, ∀ a : K i, 1 * a = a ∧ a * 1 = a ∧ a⁻¹ * a = 1 := by decide +kernel


theorem down_ok : ∀ i, ∀ x : K i, x = 1 ∨
    ((down x).x < x.x ∧ gen (front x)*down x = x) := by decide +kernel

theorem neutral : ∀ i, ∀ x : K i, rawAct 0 x = x ∧ act 0 x = x := by decide +kernel
theorem act_one : ∀ i t, rawAct t (1 : K i) = 1 := by decide +kernel
theorem v_prop : ∀ i, (v : K i) ≠ 1 ∧ (v : K i) * v = 1 := by decide +kernel
theorem add_self : ∀ a, add a a = 0 := by decide +kernel
theorem corr_one : ∀ i t, corr i t 0 = 1 ∧ corr i 0 t = 1 := by decide +kernel
theorem tag_self : ∀ i x k, act x (act x (gen k)) * corr i x x = corr i x x * (gen k) := by decide +kernel
theorem first_acts : ∀ i t, rawAct t (r : K i) =
    rawAct t w * rawAct t z * (rawAct t w)⁻¹ * (rawAct t z)⁻¹ := by decide +kernel
theorem tag_pair : ∀ i, ∀ x y : T, x.val < num i → y.val < num i →
    B i y = true → (prodTag i x y).val < num i → x.val < dimN i := by decide +kernel
theorem tag_add : ∀ i, ∀ x y : U, x.val < dimN i → y.val < dimN i →
    (prodTag i (rawTag i x) (rawTag i y)).val = (add x y).val := by decide +kernel
theorem dim_bound : ∀ i, dimN i ≤ 8 := by decide +kernel
theorem B_test : ∀ i, ∀ t : T, t.val < num i → B i t = false → ∃ j,
    rawAct t ((z : K i)*z) * (z*z)⁻¹ = little j := by decide +kernel

end Gruppen2048.Flat.L
