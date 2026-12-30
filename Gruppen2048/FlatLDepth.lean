module
public import Gruppen2048.FlatLRepresent

/-! Die sechs Untergruppen im konkreten Kern. -/
@[expose] public section
namespace Gruppen2048.Flat.L

open scoped commutatorElement
variable {i : I}

def dep (x : K i) : ℕ :=
  if x.x.val.testBit 5 then 0 else
  if x.x.val.testBit 6 || x.x.val.testBit 0 then 1 else
  if x.x.val.testBit 3 then 2 else
  if x.x.val.testBit 1 then 3 else
  if x.x.val.testBit 4 then 4 else
  if x.x.val.testBit 2 then 5 else 6

def oddZ (x : K i) := x.x.val.testBit 5

set_option maxHeartbeats 80000000
set_option Elab.async false
set_option maxRecDepth 8192

def chk_dep_inv (i : I) : Prop := ∀ x : K i, dep x⁻¹ = dep x
instance (i) : Decidable (chk_dep_inv i) := by unfold chk_dep_inv; infer_instance
def chk_dep_sq (i : I) : Prop := ∀ x : K i, 1 ≤ dep x → min 6 (dep x+2) ≤ dep (x^2)
instance (i) : Decidable (chk_dep_sq i) := by unfold chk_dep_sq; infer_instance
def chk_dep_act (i : I) : Prop := ∀ x : K i, ∀ t, 1 ≤ dep x →
    min 6 (dep x+1) ≤ dep (x*(act t x)⁻¹)
instance (i) : Decidable (chk_dep_act i) := by unfold chk_dep_act; infer_instance
def chk_odd_right (i : I) : Prop := ∀ x : K i, ∀ k,
    oddZ (x*gen k) = (oddZ x ^^ oddZ (gen k : K i))
instance (i) : Decidable (chk_odd_right i) := by unfold chk_odd_right; infer_instance
def chk_odd_act (i : I) : Prop := ∀ x : K i, ∀ t, oddZ (act t x) = oddZ x
instance (i) : Decidable (chk_odd_act i) := by unfold chk_odd_act; infer_instance
theorem odd_corr : ∀ i a b, oddZ (corr i a b) = false := by decide +kernel
def chk_odd_dep (i : I) : Prop := ∀ x : K i, oddZ x = false ↔ 1 ≤ dep x
instance (i) : Decidable (chk_odd_dep i) := by unfold chk_odd_dep; infer_instance
def chk_dep_last (i : I) : Prop := ∀ x : K i, 6 ≤ dep x → x = 1
instance (i) : Decidable (chk_dep_last i) := by unfold chk_dep_last; infer_instance

def chk_dep_mul (i : I) : Prop := ∀ x y : K i, 1 ≤ dep x → 1 ≤ dep y →
    min (dep x) (dep y) ≤ dep (x*y)
instance (i) : Decidable (chk_dep_mul i) := by unfold chk_dep_mul; infer_instance

def chk_dep_gen (i : I) : Prop := ∀ x : K i, ∀ j, 1 ≤ dep x →
    min 6 (dep x+1) ≤ dep ⁅x,(gen j : K i)⁆
instance (i) : Decidable (chk_dep_gen i) := by unfold chk_dep_gen; infer_instance



def g₁ (i : I) (a : U) : K i := act a z * z⁻¹
def g₂ (i : I) (a : U) := ⁅g₁ i a,(z : K i)⁆
def g₃ (i : I) (a : U) := ⁅g₂ i a,(z : K i)⁆
def g₄ (i : I) (a : U) := ⁅g₃ i a,(z : K i)⁆

def g₅ (i : I) (a : U) := ⁅g₄ i a,(z : K i)⁆

def chk_deep₁ (i : I) : Prop := ∀ a, bval i a = true → ∀ x : K i, 1 ≤ dep x →
    2 ≤ dep x ∨ 2 ≤ dep (x*g₁ i a) ∨ 2 ≤ dep (x*z^2) ∨ 2 ≤ dep (x*g₁ i a*z^2)
instance (i) : Decidable (chk_deep₁ i) := by unfold chk_deep₁; infer_instance
def chk_deep₂ (i : I) : Prop := ∀ a, bval i a = true → ∀ x : K i, 2 ≤ dep x →
    3 ≤ dep x ∨ 3 ≤ dep (x*g₂ i a)
instance (i) : Decidable (chk_deep₂ i) := by unfold chk_deep₂; infer_instance
def chk_deep₃ (i : I) : Prop := ∀ a, bval i a = true → ∀ x : K i, 3 ≤ dep x →
    4 ≤ dep x ∨ 4 ≤ dep (x*g₃ i a)
instance (i) : Decidable (chk_deep₃ i) := by unfold chk_deep₃; infer_instance
def chk_deep₄ (i : I) : Prop := ∀ a, bval i a = true → ∀ x : K i, 4 ≤ dep x →
    5 ≤ dep x ∨ 5 ≤ dep (x*g₄ i a)
instance (i) : Decidable (chk_deep₄ i) := by unfold chk_deep₄; infer_instance
def chk_deep₅ (i : I) : Prop := ∀ a, bval i a = true → ∀ x : K i, 5 ≤ dep x →
    x = 1 ∨ x = g₅ i a
instance (i) : Decidable (chk_deep₅ i) := by unfold chk_deep₅; infer_instance

def qty (n : ℕ) := if n = 1 then 64 else 2^(6-n)
def pack (i : I) (n : ℕ) (j : Fin (qty n)) : K i :=
  elt (match n with
    | 1 => j.val+32*(j.val/32)
    | 2 => j.val*2
    | 3 => j.val%4*2+j.val/4*16
    | 4 => j.val%2*4+j.val/2*16
    | 5 => j.val*4
    | _ => 0)
def unpack (n : ℕ) (x : K i) : Fin (qty n) :=
  let v := x.x.val
  let k := match n with
    | 1 => v%32+32*(v/64)
    | 2 => v/2
    | 3 => v/2%4+v/16*4
    | 4 => v/4%2+v/16*2
    | 5 => v/4
    | _ => 0
  ⟨k%qty n,Nat.mod_lt _ (by unfold qty; split <;> positivity)⟩

def chk_pack_ok (i : I) : Prop := ∀ n : Fin 7, 1 ≤ n.val → ∀ j : Fin (qty n.val),
    n.val ≤ dep (pack i n.val j) ∧ unpack n.val (pack i n.val j) = j
instance (i) : Decidable (chk_pack_ok i) := by unfold chk_pack_ok; infer_instance
def chk_unpack_ok (i : I) : Prop := ∀ n : Fin 7, 1 ≤ n.val → ∀ x : K i,
    n.val ≤ dep x → pack i n.val (unpack n.val x) = x
instance (i) : Decidable (chk_unpack_ok i) := by unfold chk_unpack_ok; infer_instance


def halfMul (i : I) (b : Bool) : Prop :=
  ∀ j : Fin 64, ∀ y : K i, let x : K i := elt (j.val + if b then 64 else 0)
    ; 1 ≤ dep x → 1 ≤ dep y → min (dep x) (dep y) ≤ dep (x*y)
instance (i b) : Decidable (halfMul i b) := by unfold halfMul; infer_instance

theorem whole (i : I) (h : ∀ b, halfMul i b) : chk_dep_mul i := by
  intro x y
  have he : ∃ b : Bool, ∃ j : Fin 64, x = elt (j.val + if b then 64 else 0) := by
    refine ⟨decide (64 ≤ x.x.val),⟨x.x.val%64,by omega⟩,?_⟩
    exact (by decide +kernel : ∀ i, ∀ k : K i, k = elt (k.x.val%64 + if decide (64 ≤ k.x.val) then 64 else 0)) i x
  obtain ⟨b,j,rfl⟩ := he
  exact h b j y

end Gruppen2048.Flat.L
