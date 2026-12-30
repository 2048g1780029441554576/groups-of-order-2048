module

public import Gruppen2048.LayerCanonical

/-! Der variable Anteil der Restscherung auf dem mittleren Faktor.
Auch bei nichtverschwindender Kubik sind alle hier benutzten
Assoziativitätsgleichungen gültig, da ein Argument im Kern liegt. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third

variable {d e h k : ℕ} {s : Family d e} {ω : Cubic d k}
    {S : Vec e →ₗ[F] Vec k} {B : ActionData d e k} {c : Twist s → Twist s → Vec k}
    (hω : IsTri ω) (hc : MidInput s ω S B c)

include hω hc in
theorem mid_exchange (z w : Vec e) (x y : Twist s) :
    c ((middle s).j z*x) ((middle s).j w*y) =
      c x y + c ((middle s).j z) ((middle s).j w) + B x.2 w +
        c ((middle s).j (z+w)) (x*y) - c ((middle s).j z) x - c ((middle s).j w) y := by
  let D := middle s
  have hr := multi_reduced hω
  have ha := hc.assoc (D.j z) x (D.j w*y) (by rw [D.ker,hr.left])
  have hb := hc.assoc x (D.j w) y (by rw [D.ker,hr.mid])
  have he := hc.assoc (D.j w) x y (by rw [D.ker,hr.left])
  have hf := hc.assoc (D.j z) (D.j w) (x*y) (by rw [D.ker,hr.left])
  have hw : x*D.j w = D.j w*x := (D.comm w x).symm
  rw [← mul_assoc x (D.j w) y,hw,mul_assoc (D.j w) x y] at ha
  rw [hw] at hb
  have hs : c x (D.j w) - c (D.j w) x = B x.2 w := hc.skew _ _
  rw [D.add,← hs,eq_sub_of_add_eq' ha,← sub_eq_iff_eq_add'.mpr hb,
    eq_sub_of_add_eq' he,← sub_eq_iff_eq_add'.mpr hf]
  abel

include hω hc in
theorem mid_vary (a : Vec d →ₗ[F] Vec e) :
    ∃ p : Pair d → Vec k, (∀ x, diag p x = S (a x) + B x (a x)) ∧
      Exact (fun u v => c u v - c (midMove s a u) (midMove s a v) - bil p u.2 v.2) := by
  let D := middle s
  let f (x y : Vec d) := c (D.j (a x)) (D.j (a y)) + B x (a y)
  have he (x y z) : f x y + f (x+y) z = f y z + f x (y+z) := by
    have hh := hc.assoc (D.j (a x)) (D.j (a y)) (D.j (a z))
      (by rw [D.ker,(multi_reduced hω).left])
    simp only [f,map_add,D.add,LinearMap.add_apply]
    rw [add_add_add_comm,hh]
    abel
  obtain ⟨p,b,h0,hb⟩ := split_bil (c := f) (by simp [f,D.zero,hc.left])
    (by simp [f,D.zero,hc.right]) he
  refine ⟨p,fun x => ?_,fun u => c (D.j (a u.2)) u + b u.2,fun u v => ?_⟩
  · have hh := hb x x
    rw [twice,h0,add_zero,twice,sub_eq_zero] at hh
    exact hh.symm.trans (congrArg (· + B x (a x)) (hc.sq _))
  · have hh := hb u.2 v.2
    have hm : (u*v).2 = u.2 + v.2 := rfl
    rw [adjust,midMove_apply,midMove_apply,show firstFactor s = D.j from rfl,mid_exchange hω hc,hm,map_add a]
    have hn : -(f u.2 v.2) = f u.2 v.2 := neg_eq_of_add_eq_zero_left (twice _)
    have ht : -(f u.2 v.2) - bil p u.2 v.2 + b (u.2+v.2) - b u.2 - b v.2 = 0 := by
      rw [hn,hh,add_sub_cancel_left,sub_self]
    unfold f at ht
    exact Eq.trans (by abel) ht

#print axioms mid_vary

end Gruppen2048.Binary.Fourth.Layer
