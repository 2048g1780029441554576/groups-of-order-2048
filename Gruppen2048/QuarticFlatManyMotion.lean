module

public import Gruppen2048.QuarticFlatManySilent

/-! Consequences of alignment for the normalized cocycle and its pullback. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Many

open Third Third.Pairing

variable {d e : ℕ} {a : Base d e} {p : Data a} {g : BasisChange d} {B : BasisChange e}

structure Motion (o : Origin p) (g : BasisChange d) (B : BasisChange e) extends Move p p g B where
  P : a.Q ≃* a.Q
  above : Above P g
  charP : ∀ x, a.c (P x) = a.c x
  middle : ∀ w, P (firstFactor a.S w) = firstFactor a.S (B w)
  mixed : ∀ w x, a.c x = 0 → a.mix o.j (B w) (P x) = a.mix o.j w x

theorem Move.motion (h : Move p p g B) (o : Origin p) : Nonempty (Motion o g B) := by
  obtain ⟨P,hp,hc,hm,hl⟩ := h.align o.realizes o.realizes
  exact ⟨⟨h,P,hp,hc,hm,hl⟩⟩

namespace Motion

variable {o : Origin p} (t : Motion o g B)

noncomputable def diff (x y : a.Q) := o.j x y - o.j (t.P x) (t.P y)

theorem law : a.Law t.diff :=
  Code.diff_law (x := o.realizes.code) (y := o.realizes.code) (P := t.P) t.charP

theorem mid (w) : a.middleSquare t.diff w = 0 := by
  rw [middleSquare,diff,t.middle]
  exact sub_eq_zero.mpr ((o.realizes.square w).trans
    ((t.square w).symm.trans (o.realizes.square _).symm))

theorem mix_zero (w x) (hx : a.c x = 0) : a.mix t.diff w x = 0 := by
  unfold diff
  rw [mix_sub]
  simp only [mix,skewBit,t.middle]
  exact sub_eq_zero.mpr (t.mixed w x hx).symm

theorem rad_zero {u v} (hu : polar p.q u = 0) (hv : polar p.q v = 0) :
    t.diff (firstFactor a.S u) (firstFactor a.S v) = 0 := by
  rw [diff,t.middle,t.middle,o.mid,o.mid,flat_zero _ hu,flat_zero _ hv,
    flat_zero _ (rad_map t.square hu),flat_zero _ (rad_map t.square hv),
    bit_map t.square hu,bit_map t.square hv,sub_self]

theorem reduced (w x) (hx : a.c x = 0) :
    polar p.q (o.R (t.P x)) (B w) + p.n (g x.2) (B w) =
    polar p.q (o.R x) w + p.n x.2 w := by
  have hh := t.mixed w x hx
  rwa [o.mixed,o.mixed,t.above,polar_symm _ (B w),polar_symm _ w] at hh

theorem diagonal {x} (hx : a.c x = 0) (hn : p.n x.2 = bit p.q) : t.diff x x = 0 := by
  have he := t.toMove.square_bit hx hn
  have hu := reduced_eq t.square (x := o.R x) (y := o.R (t.P x)) (fun w => by
    have hh := t.reduced w x hx
    rwa [he,hn] at hh)
  have hz (y) : bit p.q (o.R y) = 0 := by rw [← o.fixed y,bit_flat]
  rw [hz,hz,add_zero,add_zero] at hu
  rw [diff,o.diagonal hx hn,o.diagonal ((t.charP x).trans hx) (by rw [t.above,he]),
    hu,sub_self]

theorem zero_R {x} (hx : a.c x = 0) (hn : p.n x.2 = 0) (hu : o.R x = 0) :
    o.R (t.P x) = 0 := by
  have he : polar p.q (o.R (t.P x)) = 0 := by
    apply LinearMap.ext
    intro w
    obtain ⟨v,rfl⟩ := B.surjective w
    have hh := t.reduced v x hx
    rw [t.toMove.zero hx hn,hn,hu,map_zero,LinearMap.zero_apply,LinearMap.zero_apply,
      add_zero,add_zero] at hh
    exact hh
  exact (o.fixed _).symm.trans (flat_zero _ he)

theorem silent {x y} (hx : a.c x = 0) (hy : a.c y = 0) (hn : p.n x.2 = 0)
    (hm : p.n y.2 = 0) (hu : o.R x = 0) (hv : o.R y = 0) :
    t.diff x y = t.diff y x := by
  rw [diff,diff,o.silent hx hy hn hm hu hv,
    o.silent ((t.charP x).trans hx) ((t.charP y).trans hy)
      (by rw [t.above,t.toMove.zero hx hn]) (by rw [t.above,t.toMove.zero hy hm])
      (t.zero_R hx hn hu) (t.zero_R hy hm hv)]

theorem silent_left {r} (hr : polar p.q r = 0) (hs : bit p.q r = 0) (x : a.Q) :
    t.diff (firstFactor a.S r) x = 0 := by
  rw [diff,t.middle,o.silent_left hr hs,
    o.silent_left (rad_map t.square hr) ((bit_map t.square hr).trans hs),sub_self]

end Motion

end Gruppen2048.Binary.Fourth.Flat.Base.Many
