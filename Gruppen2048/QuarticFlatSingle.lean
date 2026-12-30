module

public import Gruppen2048.QuarticFlatMarks
public import Gruppen2048.QuarticFlatRadical
public import Gruppen2048.CubicAffineExtend

/-! The two scalar equations for a single radical coordinate. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base

open Third

variable {d e : ℕ} {a : Base d e} {j : a.Q → a.Q → F}

structure Single (a : Base d e) (j : a.Q → a.Q → F) where
  law : a.Law j
  r : Vec e
  n : Covec d
  L : Covec e
  lr : L r = 1
  axis : ∀ v, a.C v = 0 → quad a.S v = 0 ∨ quad a.S v = r
  mark : ∀ x : a.Q, a.c x = 0 → skewBit j (firstFactor a.S r) x = n x.2

theorem single_three {a : Base d 3} {j} (h : a.Law j) (hn : a.Strong j) :
    Nonempty (Single a j) := by
  obtain ⟨r,hr,h0,he⟩ := axis_three h hn
  obtain ⟨n,hk⟩ := mark h h0
  obtain ⟨L,hL⟩ := exists_functional_smul_self r
  have hl : L r = 1 := (scalar_cases _).resolve_left fun hz => hr
    (by rw [hz,zero_smul] at hL; exact hL.symm)
  exact ⟨⟨h,r,n,L,hl,he,hk⟩⟩

namespace Single

variable (b : Single a j)

def q (v : Vec d) := b.L (quad a.S v)

def p (v w : Vec d) := b.L (cross a.S v w + cross a.S w v)

def s := j (firstFactor a.S b.r) (firstFactor a.S b.r)

theorem diag {x} (hx : a.C x = 0) : quad a.S x = b.q x • b.r := by
  unfold q
  rcases b.axis x hx with h|h
  · rw [h,map_zero,zero_smul]
  rw [h,b.lr,one_smul]

theorem polar (x y) : b.q (x+y) = b.q x + b.q y + b.p x y := by
  rw [q,motion_quad_add,map_add,map_add]; rfl

theorem cross_eq {x y} (hx : a.C x = 0) (hy : a.C y = 0) :
    cross a.S x y + cross a.S y x = b.p x y • b.r := by
  have h := b.diag (x := x+y) (by rw [map_add,hx,hy,zero_add])
  rw [motion_quad_add,b.diag hx,b.diag hy,b.polar,add_smul,add_smul] at h
  exact add_left_cancel h

theorem skew_line (k : F) (x : Vec d) (hx : a.C x = 0) :
    skewBit j (firstFactor a.S (k • b.r)) ((0,x) : a.Q) = k * b.n x := by
  let v : a.Q := (0,x)
  rcases scalar_cases k with rfl|rfl
  · rw [zero_smul,zero_mul]
    change j 1 v + j v 1 = 0
    rw [b.law.1 v hx,b.law.2.1 v hx,zero_add]
  rw [one_smul,one_mul]; exact b.mark v hx

theorem square_line (k : F) :
    j (firstFactor a.S (k • b.r)) (firstFactor a.S (k • b.r)) = k * b.s := by
  rcases scalar_cases k with rfl|rfl
  · rw [zero_smul,zero_mul]; exact b.law.1 1 a.one
  rw [one_smul,one_mul]; rfl

theorem self {x} (hx : a.C x = 0) : b.q x * b.n x = 0 := by
  let u : a.Q := (0,x)
  have he := skew_self (x := u) b.law hx
  rw [← sq,twist_square] at he
  rw [← b.skew_line _ _ hx,← b.diag hx]
  exact he

theorem constrain {x y} (hx : a.C x = 0) (hy : a.C y = 0) :
    b.q x * b.n y = b.p x y * (b.n x + b.s) := by
  have he := obstruction b.law hx hy
  dsimp only at he
  rw [b.diag hx,b.cross_eq hx hy,b.skew_line _ _ hy,b.skew_line _ _ hx,b.square_line,
    ← mul_add] at he
  exact he

end Gruppen2048.Binary.Fourth.Flat.Base.Single
