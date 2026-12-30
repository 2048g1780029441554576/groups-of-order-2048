module

public import Gruppen2048.QuarticFlatSplit

/-! Compare conjugation of a product with the product of conjugates to recover its penultimate coordinate. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Chart

open Third

variable {n : ℕ} {G : Type} [Group G] {a : Chart (n+1) G} {s : G}
variable {l : Split a s}

structure Lift (l : Split a s) where
  u : Vec n → G
  zero : u 0 = 1
  top : ∀ x, a.X (u x) = l.E x
  act : ∀ x, l.Acts (u x) 0
  turn : ∀ x, MulAut.conj s (u x) = a.Z (form l.r (l.p x) (l.p x)) 0 * (l.i (l.p x) * u x)

theorem lift_exists (l : Split a s) : Nonempty (Lift l) := by
  have he (x) : ∃ u, (x = 0 → u = 1) ∧ a.X u = l.E x ∧ l.Acts u 0 ∧
      MulAut.conj s u = a.Z (form l.r (l.p x) (l.p x)) 0 * (l.i (l.p x) * u) := by
    by_cases h : x = 0
    · subst x
      refine ⟨1,fun _ => rfl,by rw [a.x1,map_zero],?_,?_⟩
      · rw [← a.identity]
        exact l.acts_tail _ _
      · simp only [map_one,map_zero,(form_normal _).left,a.identity,l.zero,one_mul]
    obtain ⟨u,hx,hu,ht⟩ := l.normalized (l.E x) (l.ek x)
    exact ⟨u,fun h' => absurd h' h,hx,hu,ht⟩
  choose u hu using he
  exact ⟨⟨u,(hu 0).1 rfl,fun x => (hu x).2.1,fun x => (hu x).2.2.1,fun x => (hu x).2.2.2⟩⟩

namespace Lift

variable (f : Lift l)

theorem inner (x) : a.C (a.X (f.u x)) = 0 := (f.act x).1

theorem swap (x w) : f.u x * l.i w = a.Z (det (l.p x) w) 0 * (l.i w * f.u x) := by
  rw [(f.act x).2,f.top]; rfl

theorem collect (w x v y) :
    l.i w * f.u x * (l.i v * f.u y) =
      a.Z (det (l.p x) v) (form l.r w v) * (l.i (w+v) * (f.u x * f.u y)) := by
  rw [mul_assoc,← mul_assoc (f.u x),f.swap,mul_assoc,a.pass_right (l.inner _),
    mul_assoc,← mul_assoc (l.i _),l.mul,mul_assoc,a.add_right,add_zero,zero_add]

theorem product (x y) : ∃ t,
    f.u x * f.u y = a.Z (form l.r (l.p x) (l.p y)) t * f.u (x+y) := by
  have ha : l.Acts (f.u x * f.u y) 0 := by
    have hh := (f.act x).mul (f.act y)
    simp only [Pi.zero_apply,zero_add] at hh
    exact hh
  obtain ⟨z,t,h⟩ := l.same ha (f.act (x+y)) (by rw [a.xm,f.top,f.top,f.top,map_add])
  have he := congrArg (MulAut.conj s) h
  have hi : a.C (a.X (l.i (l.p x) * f.u x)) = 0 := by
    rw [a.xm,l.x,zero_add,f.inner]
  rw [map_mul,map_mul,f.turn,f.turn,f.turn,a.rotate l.outer,mul_assoc,
    a.pass_right hi,f.collect,h,← map_add,a.pass_right (l.inner _)] at he
  simp only [a.add_right,zero_add,add_zero] at he
  have ht := (a.inj (mul_right_cancel he)).2
  have hz : z = form l.r (l.p x) (l.p y) := by
    rw [add_comm t] at ht
    exact (add_right_cancel ht).symm
  exact ⟨t,by rwa [← hz]⟩

theorem cocycle :
    ∃ c : Vec n → Vec n → F, Normal c ∧
      ∀ x y, f.u x * f.u y = a.Z (form l.r (l.p x) (l.p y)) (c x y) * f.u (x+y) := by
  choose c hc using f.product
  refine ⟨c,⟨?_,?_,?_⟩,hc⟩
  · intro x
    have h := hc 0 x
    rw [f.zero,one_mul,zero_add] at h
    exact (a.inj ((mul_right_cancel (h.symm.trans (one_mul _).symm)).trans a.identity.symm)).2
  · intro x
    have h := hc x 0
    rw [f.zero,mul_one,add_zero] at h
    exact (a.inj ((mul_right_cancel (h.symm.trans (one_mul _).symm)).trans a.identity.symm)).2
  · intro x y z
    have he := mul_assoc (f.u x) (f.u y) (f.u z)
    rw [hc,hc y,mul_assoc,hc,a.pass_right (f.inner x),hc,a.add_right,a.add_right,
      add_assoc x] at he
    exact (a.inj (mul_right_cancel he)).2

end Gruppen2048.Binary.Fourth.Flat.Chart.Lift
