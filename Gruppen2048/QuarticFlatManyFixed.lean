module

public import Gruppen2048.QuarticFlatManyDescent
public import Gruppen2048.CubicRestriction

/-! A stable family of middle squares and radical marks has a fixed sheet in every dimension. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Many

open Third Third.Pairing

variable {d e : ℕ} {a : Base d e} {p : Data a} {g : BasisChange d} {B : BasisChange e}

namespace Motion

variable {o : Origin p} (t : Motion o g B)

theorem correction :
    ∃ T : Vec d →ₗ[F] Vec e, (∀ v, polar p.q (T v) = 0) ∧
      ∀ x, a.c x = 0 → t.diff x x = p.n x.2 (T x.2) + bit p.q (T x.2) := by
  obtain ⟨f,hf,hd,hz⟩ := t.descended
  let k := fun x y => f (retract a x) (retract a y)
  have hk : Normal k := by
    refine ⟨fun x => ?_,fun x => ?_,fun x y z => ?_⟩
    · simp only [k,map_zero,hf.left]
    · simp only [k,map_zero,hf.right]
    · simp only [k,map_add,hf.assoc]
  obtain ⟨q,hq⟩ := Scalar.represent hk
  have hh : ∃ T : Vec d →ₗ[F] Vec e, ∀ x, Scalar.value q x = p.n x (T x) + bit p.q (T x) := by
    apply (scalar_restriction p.n (bit p.q) (scalarPair q)).mpr
    constructor
    · intro v hv
      change Scalar.value q v = 0
      rw [← hq]
      let x : a.Q := (0,retract a v)
      exact (hd x (retract_mem _ _)).symm.trans
        (t.diagonal (x := x) (retract_mem a v) ((p.n_retract v).trans hv))
    intro v w hv hw
    have hu := hk.diagonal v w
    have he : k v w = k w v := hz _ _ (retract_mem _ _) (retract_mem _ _)
      ((p.n_retract _).trans hv) ((p.n_retract _).trans hw)
    rw [hq,hq,hq,diag_add,he,tensor_add_self] at hu
    exact add_left_cancel hu
  obtain ⟨T,hT⟩ := hh
  refine ⟨(rad p.q).comp T,fun v => rad_mem _ _,fun x hx => ?_⟩
  have he : k x.2 x.2 = f x.2 x.2 := by simp only [k,retract_id a hx]
  rw [hd x hx,← he,hq,hT,LinearMap.comp_apply,p.n_rad,bit_rad _ (rad_mem _ _)]
  rfl

include t in
theorem fixed : Code.Over o.realizes.code o.realizes.code g := by
  obtain ⟨T,hT,he⟩ := t.correction
  obtain ⟨l,hl,hr⟩ := t.split_rad
  apply (Code.over_square (x := o.realizes.code) (y := o.realizes.code) (P := t.P)
    t.above t.charP).mpr
  refine ⟨T,l,hl,?_⟩
  change ∀ x : a.Q, a.c x = 0 →
    o.j x x - o.j (t.P (a.shear T x)) (t.P (a.shear T x)) = l (quad a.S x.2)
  intro x hx
  have hh := he x hx
  have hu : a.c (t.P x) = 0 := (t.charP x).trans hx
  have hm := t.mixed (T x.2) x hx
  rw [o.realizes.mark _ (hT _) _ hx] at hm
  have hs : o.j (firstFactor a.S (B (T x.2))) (firstFactor a.S (B (T x.2))) =
      bit p.q (T x.2) := (o.realizes.square _).trans
    ((t.square _).trans (bit_rad _ (hT _)).symm)
  rw [shear_mul,map_mul,t.middle,square_shift o.law hu (a.first _),skew_swap,hs,
    hr _ (p.axis _ hx)]
  change o.j x x - (o.j (t.P x) (t.P x) + _ + a.mix o.j (B (T x.2)) (t.P x)) = 0
  rw [hm]
  unfold diff at hh
  linear_combination hh

end Motion

theorem Move.fixed (h : Move p p g B) (o : Origin p) : Code.Over o.realizes.code o.realizes.code g :=
  (h.motion o).some.fixed

set_option Elab.async false in
#print axioms Move.fixed
set_option Elab.async false in
#print axioms extract
set_option Elab.async false in
#print axioms realize

end Gruppen2048.Binary.Fourth.Flat.Base.Many
