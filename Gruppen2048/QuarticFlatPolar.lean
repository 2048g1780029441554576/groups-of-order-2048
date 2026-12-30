module

public import Gruppen2048.QuarticFlatSkew

/-! A cocycle identity for squares and commutators in the character kernel. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base

open Third

variable {d e : ℕ} {a : Base d e} {j : a.Q → a.Q → F}

theorem skew_swap (x y : a.Q) : skewBit j x y = skewBit j y x := add_comm _ _

theorem skew_square (h : a.Law j) {x y : a.Q} (hx : a.c x = 0) (hy : a.c y = 0) :
    skewBit j (x*x) y = skewBit j x (x*y) + skewBit j x (y*x) := by
  have h1 := h.2.2 x x y hx hx hy
  have h2 := h.2.2 y x x hy hx hx
  have h3 := h.2.2 x y x hx hy hx
  unfold skewBit
  linear_combination (norm := ring_nf) h1 - h2 - h3
  simp [show (2 : F) = 0 by decide +kernel]

theorem skew_self (h : a.Law j) {x : a.Q} (hx : a.c x = 0) : skewBit j (x*x) x = 0 := by
  rw [skew_square h hx hx,tensor_add_self]

theorem skew_central (h : a.Law j) {x v r : a.Q} (hx : a.c x = 0) (hv : a.c v = 0)
    (hr : r ∈ series a.Q 1) :
    skewBit j x (r*v) + skewBit j x v =
      skewBit j r x + j r (x*v) + j r (v*x) := by
  have h1 := h.2.2 x r v hx (a.kills hr) hv
  have h2 := h.2.2 r x v (a.kills hr) hx hv
  have h3 := h.2.2 r v x (a.kills hr) hv hx
  rw [central hr x] at h1
  unfold skewBit
  linear_combination (norm := ring_nf) -h1 + h2 + h3
  simp [show (2 : F) = 0 by decide +kernel]

theorem skew_bracket (h : a.Law j) {x y r : a.Q} (hx : a.c x = 0) (hy : a.c y = 0)
    (hr : r ∈ series a.Q 1) (he : x*y = r*(y*x)) :
    skewBit j (x*x) y = skewBit j r x + j r r := by
  have hz : a.c (y*x) = 0 := by rw [a.mul,hy,hx,zero_add]
  rw [skew_square h hx hy,he,skew_central h hx hz hr,← mul_assoc x y x,he,
    mul_assoc r,add_assoc]
  have hc := a.kills hr
  have ht := h.2.2 r r (y*x*x) hc hc (by rw [a.mul,hz,hx,zero_add])
  have hs : r*r = 1 := by rw [← sq]; exact ((series_succ_eq_bot_iff 1).mp (twist_second a.S)).1 r hr
  rw [hs,h.1 _ (by rw [a.mul,hz,hx,zero_add]),add_zero] at ht
  rw [← (ht.trans (add_comm _ _))]

theorem square_on_middle (h : a.Law j) {x y : a.Q}
    (hx : x ∈ series a.Q 1) (hy : y ∈ series a.Q 1) :
    j (x*y) (x*y) = j x x + j y y + skewBit j x y := by
  have h1 := h.2.2 x y (x*y) (a.kills hx) (a.kills hy) (a.kills ((series a.Q 1).mul_mem hx hy))
  have h2 := h.2.2 y x y (a.kills hy) (a.kills hx) (a.kills hy)
  have h3 := h.2.2 x y y (a.kills hx) (a.kills hy) (a.kills hy)
  have hs : y*y = 1 := by rw [← sq]; exact ((series_succ_eq_bot_iff 1).mp (twist_second a.S)).1 y hy
  rw [← mul_assoc y x y,central hx y,mul_assoc x y y,hs,mul_one] at h1
  rw [central hx y] at h2
  rw [hs,h.2.1 _ (a.kills hx)] at h3
  unfold skewBit
  linear_combination (norm := ring_nf) h1 - h2 + h3
  simp [show (4 : F) = 0 by decide +kernel]

end Gruppen2048.Binary.Fourth.Flat.Base
