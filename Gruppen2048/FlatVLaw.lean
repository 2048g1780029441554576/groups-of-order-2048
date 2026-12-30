module
public import Gruppen2048.FlatVSpine

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L
variable {G : Type} [Group G] {i : I}

def digit (i : I) (j : ℕ) : Fin 2 := ⟨i.val / 2^j % 2,by omega⟩
def tbl (i : I) := Table.long (digit i 0) (digit i 1) (digit i 2) (digit i 3)

theorem restore : ∀ i, i = code (digit i 0) (digit i 1) (digit i 2) (digit i 3) := by
  decide +kernel

theorem digits_right (i : I) (x : K i) (k) :
    digits (x*gen k) = (tbl i).prod (digits x) (digits (gen k : K i)) := by
  have hh (a b e f) (x : K (code a b e f)) :
      digits (x*gen k) = (tbl (code a b e f)).prod (digits x)
        (digits (gen k : K (code a b e f))) := by
    have he : ∀ a b e f, digit (code a b e f) 0 = a ∧ digit (code a b e f) 1 = b ∧
        digit (code a b e f) 2 = e ∧ digit (code a b e f) 3 = f := by decide +kernel
    obtain ⟨h₁,h₂,h₃,h₄⟩ := he a b e f
    unfold tbl
    rw [h₁,h₂,h₃,h₄]
    exact digits_mul _ _ _ _ _ _
  revert x
  rw [restore i]
  exact hh _ _ _ _

def readK (B T Z : G) (x : K i) : G := B^(digits x).1.val * T^(digits x).2.1.val * Z^(digits x).2.2.val

def readHom {B T Z : G} (h : (tbl i).Laws B T Z) : K i →* G where
  toFun := readK B T Z
  map_one' := by simp [readK,digits,show (1 : K i).x = 0 from rfl]
  map_mul' x y := by
    have hg (x : K i) (k : Fin 3) :
        readK B T Z (x*gen k) = readK B T Z x * readK B T Z (gen k : K i) := by
      unfold readK
      rw [digits_right]
      exact h.read_prod _ _
    induction y using ind with
    | h =>
      have ho : readK B T Z (1 : K i) = 1 := by simp [readK,digits,show (1 : K i).x = 0 from rfl]
      rw [mul_one,ho,mul_one]
    | step y ih k => rw [← mul_assoc,hg,hg,ih,mul_assoc]

@[simp] theorem read_b {B T Z : G} (h : (tbl i).Laws B T Z) : readHom h w = B := by
  change readK B T Z (w : K i) = _
  simp [readK,digits,w,elt]

@[simp] theorem read_t {B T Z : G} (h : (tbl i).Laws B T Z) : readHom h r = T := by
  change readK B T Z (r : K i) = _
  simp [readK,digits,r,elt]

@[simp] theorem read_z {B T Z : G} (h : (tbl i).Laws B T Z) : readHom h z = Z := by
  change readK B T Z (z : K i) = _
  simp [readK,digits,z,elt]

end Gruppen2048.Flat.V
