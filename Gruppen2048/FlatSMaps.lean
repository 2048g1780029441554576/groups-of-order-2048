module
public import Gruppen2048.FlatSBase

/-! Die acht Wirkungen und ihr Faktorensatz auf den beiden Ebenen. -/

@[expose] public section
namespace Gruppen2048.Flat.S

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
set_option Elab.async false

def B (x : U) := x.val.testBit 0
def C (x : U) := x.val.testBit 1
def Q (x : U) := x.val.testBit 2
def ok (i : I) (b : Bool) (x : U) : Bool :=
  if b then Q x == ((i.val.testBit 0) && (B x ^^ C x)) else !C x

theorem neutral : ∀ i, ∀ x : K i, act 0 x = x := by decide +kernel
theorem act_one : ∀ i a, act a (1 : K i) = 1 := by decide +kernel
theorem act_right : ∀ i a, ∀ x : K i, ∀ k, act a (x*gen k) = act a x * act a (gen k) := by
  decide +kernel

theorem corr_one : ∀ i x, corr i x 0 = 1 ∧ corr i 0 x = 1 := by decide +kernel
theorem corr_right : ∀ i x y, ∀ k, act x (act y (gen k)) * corr i x y = corr i x y * act (add x y) (gen k) := by
  decide +kernel

theorem corr_assoc : ∀ i b x y t, ok i b x = true → ok i b y = true → ok i b t = true →
    corr i x y * corr i (add x y) t = act x (corr i y t) * corr i x (add y t) := by
  decide +kernel

theorem central : ∀ i, ∀ x : K i, v*x = x*v := by decide +kernel
theorem v_prop : ∀ i, (v : K i) ≠ 1 ∧ (v : K i) * v = 1 := by decide +kernel
theorem center : ∀ i, ∀ x : K i, x*w = w*x → x*z = z*x → x = 1 ∨ x = v := by decide +kernel

end Gruppen2048.Flat.S
