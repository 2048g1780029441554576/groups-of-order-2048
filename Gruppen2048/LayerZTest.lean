module

public import Gruppen2048.LayerZShear

/-! Die Umkehrung für reine Schnittwechsel über demselben Elternteil.
Dadurch sind die Spalten Z → U genau erfasst. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}
    {ω : Cubic d k} {S S' : Vec e →ₗ[F] Vec k} {B B' : ActionData d e k}

theorem exact_mid {f f' : Twist A.s → Twist A.s → Vec k}
    (hf : MidInput A.s ω S B f) (hf' : MidInput A.s ω S' B' f')
    {p : Pair d → Vec k} (he : Exact (fun x y => f x y - topAdd f' p x y)) :
    S = S' ∧ B = B' := by
  obtain ⟨b,hb⟩ := he
  let D := middle A.s
  have hz : (1 : Twist A.s).2 = 0 := rfl
  have h0 : b 1 = 0 := by
    have hh := hb 1 1
    simp [adjust,hf.left,hf'.left,topAdd,hz,bil] at hh
    exact hh
  have hj (w) : (D.j w).2 = 0 := rfl
  constructor
  · apply LinearMap.ext
    intro w
    have hh := hb (D.j w) (D.j w)
    have h2 : D.j w * D.j w = 1 := by rw [← D.add,twice,D.zero]
    rw [adjust,topAdd,hj,h2,h0,add_zero,sub_sub,twice,sub_zero] at hh
    have hs : f (D.j w) (D.j w) = S w := hf.sq _
    have ht : f' (D.j w) (D.j w) = S' w := hf'.sq _
    simpa [hs,ht,bil,sub_eq_zero] using hh
  · apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro w
    let y : Twist A.s := (0,x)
    have h1 := hb y (D.j w)
    have h2 := hb (D.j w) y
    rw [adjust,topAdd,hj,sub_sub] at h1
    rw [adjust,topAdd,hj,D.comm,sub_sub,add_comm (b (D.j w))] at h2
    have ht := add_right_cancel (sub_left_inj.mp (h1.trans h2.symm))
    simp [bil] at ht
    have he : f y (D.j w) - f' y (D.j w) = f (D.j w) y - f' (D.j w) y := ht
    have ha : f y (D.j w) - f (D.j w) y = B x w := hf.skew y w
    have hc : f' y (D.j w) - f' (D.j w) y = B' x w := hf'.skew y w
    rw [← ha,← hc,sub_eq_iff_eq_add.mp he]
    abel

theorem shift_pull_iff (g : Pair d → Vec h)
    {f f' : Twist A.s → Twist A.s → Vec k} (hω : IsTri ω)
    (hf : MidInput A.s ω S B f) (hf' : MidInput A.s ω S' B' f') :
    (∃ p : Pair d → Vec k, Exact (fun x y =>
      f ((parent A g).π x) ((parent A g).π y) -
      topAdd f' p ((parent A g).π x) ((parent A g).π y))) ↔
      ∃ a : Vec h →ₗ[F] Vec k, S = S' + a.comp A.S ∧ B = B' + lastAction A a := by
  constructor
  · rintro ⟨p,hp⟩
    have hn : Normal (fun x y => f x y - topAdd f' p x y) := by
      have hz : (1 : Twist A.s).2 = 0 := rfl
      exact ⟨fun x => by simp [hf.left,hf'.left,topAdd,hz,bil],
        fun x => by simp [hf.right,hf'.right,topAdd,hz,bil]⟩
    obtain ⟨a,ha⟩ := (exact_inflation (parent A g) hn).mp hp
    refine ⟨a,exact_mid hf (mid_shift A g hf' a) (p := p) ?_⟩
    convert ha using 1
    funext x y
    simp only [topAdd]
    symm
    rw [← sub_neg_eq_add,neg_eq_of_add_eq_zero_left (twice (a _))]
    abel
  · rintro ⟨a,rfl,rfl⟩
    exact shift_pull g a hω hf hf'

theorem last_column (a : Vec h →ₗ[F] Vec k) :
    shearMatrix r (0,0,a) = (0,a.comp A.S,lastAction A a) := by
  apply Prod.ext
  · exact map_zero (motionMap A.s A.S A.B)
  apply Prod.ext
  · ext w
    simp [shearMatrix,shearColumn]
  · apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro w
    change shearAction r (0,0,a) x w = a (A.B x w)
    simp [action_eval]

#print axioms shift_pull_iff
#print axioms last_column

end Gruppen2048.Binary.Fourth.Layer
