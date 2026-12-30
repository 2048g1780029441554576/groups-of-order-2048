module

public import Gruppen2048.QuarticFlatStrong
public import Gruppen2048.CubicLineLaw

/-! The skew part on the middle layer factors through the quotient by squares in the character kernel. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base

open Third

variable {d e : ℕ} {a : Base d e} {j : a.Q → a.Q → F}

theorem fst_of_first {x : a.Q} (hx : x ∈ series a.Q 1) : firstFactor a.S x.1 = x :=
  Prod.ext rfl ((Frame.twist_mem_first _).mp hx).symm

theorem central {x : a.Q} (hx : x ∈ series a.Q 1) (v : a.Q) : v*x = x*v :=
  Subgroup.mem_center_iff.mp (((series_succ_eq_bot_iff 1).mp (twist_second a.S)).2 hx) v

def skewBit (j : a.Q → a.Q → F) (x y : a.Q) := j x y + j y x

theorem skew_mul (h : a.Law j) {x y z}
    (hx : x ∈ series a.Q 1) (hy : a.c y = 0) (hz : a.c z = 0) :
    skewBit j x (y*z) = skewBit j x y + skewBit j x z := by
  have hc := a.kills hx
  have h1 := h.2.2 x y z hc hy hz
  have h2 := h.2.2 y x z hy hc hz
  have h3 := h.2.2 y z x hy hz hc
  rw [central hx y] at h2
  rw [central hx z] at h3
  unfold skewBit
  have ht := tensor_add_self (j y x)
  have ht' := tensor_add_self (j z x)
  linear_combination (norm := ring_nf) -h1 + h2 + h3 - ht - ht'
  simp [show (2 : F) = 0 by decide +kernel]

def pair (a : Base d e) (j : a.Q → a.Q → F) (w v : Vec e) :=
  skewBit j (firstFactor a.S w) (firstFactor a.S v)

theorem pair_swap (w v) : a.pair j w v = a.pair j v w := add_comm _ _

theorem pair_add (h : a.Law j) (w u v) : a.pair j w (u+v) = a.pair j w u + a.pair j w v := by
  have he : firstFactor a.S (u+v) = firstFactor a.S u * firstFactor a.S v := by
    change (u+v,(0 : Vec d)) = (u+v+cross a.S 0 0,0+0)
    simp [cross]
  unfold pair
  rw [he,skew_mul h (a.first w) (a.kills (a.first u)) (a.kills (a.first v))]

def alternating (h : a.Law j) : Vec e →ₗ[F] Covec e where
  toFun w := lineAdditive _ (pair_add h w)
  map_add' u v := by
    apply LinearMap.ext
    intro w
    simp only [lineAdditive_apply,LinearMap.add_apply]
    rw [pair_swap (u+v),pair_add h,pair_swap w u,pair_swap w v]
  map_smul' t v := by
    apply LinearMap.ext
    intro w
    rcases scalar_cases t with rfl|rfl
    · simp only [RingHom.id_apply,zero_smul,LinearMap.zero_apply,lineAdditive_apply]
      simpa only [zero_add,tensor_add_self] using
        (show a.pair j (0+0) w = a.pair j 0 w + a.pair j 0 w by
          rw [pair_swap (0+0),pair_add h,pair_swap w])
    · simp only [RingHom.id_apply,one_smul]

theorem alternating_diag (h : a.Law j) (x) : alternating h x x = 0 := tensor_add_self _

theorem alternating_nonzero (h : a.Law j) (hn : a.Strong j) : alternating h ≠ 0 := by
  obtain ⟨x,hx,y,hy,he⟩ := hn
  intro hh
  have hz : a.pair j x.1 y.1 = 0 := LinearMap.congr_fun (LinearMap.congr_fun hh x.1) y.1
  rw [pair,fst_of_first hx,fst_of_first hy,skewBit] at hz
  exact he (add_right_cancel (hz.trans (tensor_add_self _).symm))

theorem square_radical (h : a.Law j) (v : Vec d) (hv : a.C v = 0) :
    quad a.S v ∈ LinearMap.ker (alternating h) := by
  rw [LinearMap.mem_ker]
  apply LinearMap.ext
  intro w
  change a.pair j (quad a.S v) w = 0
  let x : a.Q := (0,v)
  have he : x ^ 2 = firstFactor a.S (quad a.S v) := twist_square a.S x
  rw [pair_swap,pair,← he,sq]
  exact (skew_mul (y := x) (z := x) h (a.first w) hv hv).trans (tensor_add_self _)

end Gruppen2048.Binary.Fourth.Flat.Base
