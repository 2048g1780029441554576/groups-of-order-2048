module

public import Gruppen2048.QuarticFlatManyMotion

/-! A radical-normalized splitting and descent of the aligned difference to the top space. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Many.Motion

open Third Third.Pairing

variable {d e : ℕ} {a : Base d e} {p : Data a} {g : BasisChange d} {B : BasisChange e}
    {o : Origin p} (t : Motion o g B)

theorem split_rad :
    ∃ l, a.SplitOn t.diff l ∧ ∀ w, polar p.q w = 0 → l w = 0 := by
  obtain ⟨k,hk⟩ := split_exists t.law t.mid
  refine ⟨fun w => k w - k (rad p.q w),⟨by dsimp only; rw [map_zero,sub_self],fun u v => ?_⟩,
    fun w hw => by dsimp only; rw [rad_id _ hw,sub_self]⟩
  have he := hk.2 (rad p.q u) (rad p.q v)
  rw [t.rad_zero (rad_mem _ _) (rad_mem _ _),zero_add] at he
  dsimp only
  rw [map_add,he]
  linear_combination hk.2 u v

theorem descended :
    ∃ f : Vec d → Vec d → F, Normal f ∧ (∀ x, a.c x = 0 → t.diff x x = f x.2 x.2) ∧
      ∀ v w, a.C v = 0 → a.C w = 0 → p.n v = 0 → p.n w = 0 → f v w = f w v := by
  obtain ⟨k,hk,hr⟩ := t.split_rad
  let l := extend t.diff k
  have hl : l 1 = 0 := (extend_middle t.law k 0).trans hk.1
  let z := fun x y => t.diff x y - coboundary l x y
  have he : a.Law z := t.law.sub (law_coboundary hl)
  have he' (r x) (hx : a.c x = 0) : z (firstFactor a.S r) x = 0 :=
    sub_eq_zero.mpr (extend_left t.law hk r x hx)
  have he'' (r x) (hx : a.c x = 0) : z x (firstFactor a.S r) = 0 := by
    have hu : a.mix z r x = 0 := by
      unfold z; rw [mix_sub,t.mix_zero r x hx,mix_coboundary,sub_self]
    rwa [mix,skewBit,he' r x hx,zero_add] at hu
  obtain ⟨f,hf,hu,_⟩ := residual he he' he''
  refine ⟨f,hf,fun x hx => ?_,fun v w hv hw hn hm => ?_⟩
  · rw [← hu x x hx hx]
    dsimp only [z,l]
    rw [coboundary_square,extend_middle t.law,hr _ (p.axis _ hx),sub_zero]
  obtain ⟨x,rfl,hx⟩ := o.lift_zero hv
  obtain ⟨y,rfl,hy⟩ := o.lift_zero hw
  let r := cross a.S x.2 y.2 + cross a.S y.2 x.2
  have h0 := p.cross_mem hv hw
  have hh : l (x*y) = l (y*x) := by
    have hh := he' r (y*x) (by rw [a.mul,show a.c y = 0 from hw,show a.c x = 0 from hv,zero_add])
    dsimp only [z] at hh
    rw [t.silent_left h0 (Origin.cross_bit hv hw hn hm),coboundary,
      show l (firstFactor a.S r) = 0 from (extend_middle t.law k r).trans (hr _ h0),
      zero_add,zero_sub,neg_eq_zero,sub_eq_zero] at hh
    exact (congrArg l (a.exchange x y)).trans hh.symm
  rw [← hu x y hv hw,← hu y x hw hv]
  dsimp only [z]
  rw [t.silent hv hw hn hm hx hy,coboundary,coboundary,hh,add_comm (l x)]

end Gruppen2048.Binary.Fourth.Flat.Base.Many.Motion
