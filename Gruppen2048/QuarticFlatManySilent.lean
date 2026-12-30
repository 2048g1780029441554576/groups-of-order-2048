module

public import Gruppen2048.QuarticFlatManyTransport

/-! The normalized diagonal on the affine fibre and commutators on the kernel of the marks. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Many

open Third Third.Pairing

variable {d e : ℕ} {a : Base d e} {p : Data a} {g : BasisChange d} {B : BasisChange e}

theorem Move.back (h : Move p p g B) {w} (hw : polar p.q (B w) = 0) : polar p.q w = 0 := by
  apply LinearMap.ext
  intro t
  rw [← polar_map h.square,hw,LinearMap.zero_apply,LinearMap.zero_apply]

theorem Move.zero (h : Move p p g B) {v} (hv : a.C v = 0) (hn : p.n v = 0) :
    p.n (g v) = 0 := by
  apply LinearMap.ext
  intro w
  rw [← p.n_rad (g v) w,LinearMap.zero_apply]
  obtain ⟨u,hu⟩ := B.surjective (rad p.q w)
  rw [← hu,h.mark v hv u (h.back (hu.symm ▸ rad_mem p.q w)),hn,LinearMap.zero_apply]

theorem Move.square_bit (h : Move p p g B) {v} (hv : a.C v = 0) (hn : p.n v = bit p.q) :
    p.n (g v) = bit p.q := by
  apply LinearMap.ext
  intro w
  rw [← p.n_rad (g v) w,bit_eq]
  obtain ⟨u,hu⟩ := B.surjective (rad p.q w)
  have he := h.back (show polar p.q (B u) = 0 by rw [hu,rad_mem])
  rw [← hu,h.mark v hv u he,h.square,hn,bit_rad _ he]

namespace Origin

variable (o : Origin p)

theorem diagonal {x} (hx : a.c x = 0) (hn : p.n x.2 = bit p.q) :
    o.j x x = Scalar.value p.q (o.R x) := by
  rw [j,o.b.diagonal,o.b.square _ hx hn,hn,zero_add,tensor_add_self,add_zero]
  rfl

theorem lift_zero {v} (hv : a.C v = 0) : ∃ x : a.Q, x.2 = v ∧ o.R x = 0 := by
  let x : a.Q := (0,v)
  refine ⟨firstFactor a.S (o.R x) * x,zero_add _,?_⟩
  rw [o.add _ x (a.kills (a.first _)) hv,o.middle,o.fixed,twice]

theorem cross_bit {x y} (hx : a.C x = 0) (hy : a.C y = 0)
    (hn : p.n x = 0) (hm : p.n y = 0) :
    bit p.q (cross a.S x y + cross a.S y x) = 0 := by
  have hh := p.fits x y hx hy
  dsimp only at hh
  rw [hn,hm,LinearMap.zero_apply,LinearMap.zero_apply,zero_add] at hh
  exact hh.symm

theorem silent {x y} (hx : a.c x = 0) (hy : a.c y = 0) (hn : p.n x.2 = 0)
    (hm : p.n y.2 = 0) (hu : o.R x = 0) (hv : o.R y = 0) : o.j x y = o.j y x := by
  have he := cross_bit hx hy hn hm
  rw [map_add,← deltaWords_sub_eq_add,sub_eq_zero] at he
  rw [j,j,hu,hv,Lift.coc,Lift.coc,o.b.skew _ _ hx hy hn hm,hn,hm,LinearMap.zero_apply,
    LinearMap.zero_apply,Lift.carry,Lift.carry,he,mul_comm (bit _ x.1),add_comm (bit _ x.1)]

theorem silent_left {r} (hr : polar p.q r = 0) (hs : bit p.q r = 0) (x : a.Q) :
    o.j (firstFactor a.S r) x = 0 := by
  rw [j,o.middle,flat_zero _ hr,(Scalar.normal _).left,zero_add]
  change o.b.q.read (o.b.t 0 x.2) + p.n 0 x.1 +
    (bit p.q r * bit p.q x.1 + (bit p.q r + bit p.q x.1) * bit p.q (cross a.S 0 x.2)) = _
  simp [o.b.left,o.b.q.zero,hs,cross]

end Origin

end Gruppen2048.Binary.Fourth.Flat.Base.Many
