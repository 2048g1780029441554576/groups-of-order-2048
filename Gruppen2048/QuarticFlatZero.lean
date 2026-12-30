module

public import Gruppen2048.QuarticFlatMarks

/-! Restricting a normalized cocycle and changing the section over the middle subgroup. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base

open Third

variable {d e : ℕ} {a : Base d e} {j k : a.Q → a.Q → F}

theorem square_shift (h : a.Law j) {x r : a.Q} (hx : a.c x = 0)
    (hr : r ∈ series a.Q 1) :
    j (x*r) (x*r) = j x x + j r r + skewBit j x r := by
  have hc := a.kills hr
  have h1 := h.2.2 x r (x*r) hx hc (by rw [a.mul,hx,hc,zero_add])
  have h2 := h.2.2 r x r hc hx hc
  have h3 := h.2.2 x r r hx hc hc
  have hs : r*r = 1 := by rw [← sq]; exact ((series_succ_eq_bot_iff 1).mp (twist_second a.S)).1 r hr
  rw [← mul_assoc r x r,← central hr x,mul_assoc x r r,hs,mul_one] at h1
  rw [← central hr x] at h2
  rw [hs,h.2.1 _ hx] at h3
  unfold skewBit
  linear_combination (norm := ring_nf) h1 - h2 + h3
  simp [show (4 : F) = 0 by decide +kernel]

theorem Law.middle (h : a.Law j) :
    Normal (fun x y => j (firstFactor a.S x) (firstFactor a.S y)) := by
  refine ⟨fun x => h.1 _ (a.kills (a.first x)),fun x => h.2.1 _ (a.kills (a.first x)),?_⟩
  intro x y z
  rw [a.tap_add,a.tap_add]
  exact h.2.2 _ _ _ (a.kills (a.first x)) (a.kills (a.first y)) (a.kills (a.first z))

def coboundary (f : a.Q → F) (x y : a.Q) := f x + f y - f (x*y)

theorem Law.sub (hj : a.Law j) (hk : a.Law k) : a.Law (fun x y => j x y - k x y) :=
  ⟨fun x hx => by dsimp only; rw [hj.1 x hx,hk.1 x hx,sub_self],
   fun x hx => by dsimp only; rw [hj.2.1 x hx,hk.2.1 x hx,sub_self],
   fun x y z hx hy hz => by
     rw [sub_add_sub_comm,hj.2.2 x y z hx hy hz,hk.2.2 x y z hx hy hz,sub_add_sub_comm]⟩

theorem law_coboundary {f : a.Q → F} (h : f 1 = 0) : a.Law (coboundary f) :=
  ⟨fun x _ => by simp [coboundary,h],fun x _ => by simp [coboundary,h],
   fun x y z _ _ _ => by simp only [coboundary,mul_assoc]; abel⟩

def Boundary (a : Base d e) (j : a.Q → a.Q → F) : Prop :=
  ∃ f : a.Q → F, f 1 = 0 ∧ ∀ x y, a.c x = 0 → a.c y = 0 → j x y = coboundary f x y

def SplitOn (a : Base d e) (j : a.Q → a.Q → F) (l : Vec e → F) : Prop :=
  l 0 = 0 ∧ ∀ v w, j (firstFactor a.S v) (firstFactor a.S w) + l (v+w) = l v + l w

def extend (j : a.Q → a.Q → F) (l : Vec e → F) (x : a.Q) :=
  l x.1 - j (firstFactor a.S x.1) (0,x.2)

theorem extend_middle (h : a.Law j) (l : Vec e → F) (v) :
    extend j l (firstFactor a.S v) = l v := by
  change l v - j (firstFactor a.S v) 1 = _
  rw [h.2.1 _ (a.kills (a.first _)),sub_zero]

theorem extend_left (h : a.Law j) {l} (hl : a.SplitOn j l) (v) (x : a.Q) (hx : a.c x = 0) :
    j (firstFactor a.S v) x = coboundary (extend j l) (firstFactor a.S v) x := by
  let y : a.Q := (0,x.2)
  have he := h.2.2 (firstFactor a.S v) (firstFactor a.S x.1) y
    (a.kills (a.first _)) (a.kills (a.first _)) hx
  have ht : firstFactor a.S x.1 * y = x := by rw [tap_mul]; simp [y]; rfl
  rw [ht,← a.tap_add] at he
  dsimp only [y] at he
  rw [coboundary,extend_middle h,tap_mul]
  simp only [extend]
  linear_combination -he + hl.2 v x.1

end Gruppen2048.Binary.Fourth.Flat.Base
