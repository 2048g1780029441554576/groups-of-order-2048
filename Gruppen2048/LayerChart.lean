module

public import Gruppen2048.QuarticShear

/-! Ein zentraler Quotient mit festem Schnitt. Der Fehler einer Kokette
darf eine vom Quotienten aufgeblasene 3-Kokette sein. Dadurch kann derselbe
Abstieg für P → H und H → V benutzt werden. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third

variable {G H : Type} [Group G] [Group H] {d h k : ℕ}

structure Chart (G H : Type) [Group G] [Group H] (h : ℕ) where
  π : G →* H
  j : Vec h → G
  s : H → G
  z : G → Vec h
  add : ∀ a b, j (a+b) = j a * j b
  comm : ∀ a x, j a * x = x * j a
  zero : j 0 = 1
  one : s 1 = 1
  ker : ∀ a, π (j a) = 1
  sec : ∀ a, π (s a) = a
  coord : ∀ a x, z (j a * x) = a + z x
  norm : ∀ a, z (s a) = 0
  split : ∀ x, j (z x) * s (π x) = x

def diff {M : Type} [AddCommGroup M] (t : H → H → M) (x y z : H) :=
  t x y + t (x*y) z - t x (y*z) - t y z

structure Normal {M : Type} [AddCommGroup M] (t : H → H → M) : Prop where
  left : ∀ x, t 1 x = 0
  right : ∀ x, t x 1 = 0

structure Reduced (ω : H → H → H → Vec k) : Prop where
  left : ∀ y z, ω 1 y z = 0
  mid : ∀ x z, ω x 1 z = 0
  right : ∀ x y, ω x y 1 = 0

namespace Chart

variable (D : Chart G H h)

def factor (x y : H) := D.z (D.s x * D.s y)

theorem z_one : D.z 1 = 0 := D.one ▸ D.norm 1

theorem z_j (w : Vec h) : D.z (D.j w) = w := by
  simpa only [mul_one,D.z_one,add_zero] using D.coord w 1

theorem norm_factor : Normal D.factor :=
  ⟨fun x => by rw [factor,D.one,one_mul,D.norm],
   fun x => by rw [factor,D.one,mul_one,D.norm]⟩

theorem z_mul (x y : G) : D.z (x*y) = D.z x + D.z y + D.factor (D.π x) (D.π y) := by
  have he : x*y = D.j (D.z x + D.z y) * (D.s (D.π x) * D.s (D.π y)) := by
    rw [D.add, mul_assoc,← mul_assoc (D.j (D.z y)),D.comm (D.z y) (D.s _),
      mul_assoc (D.s _),D.split,← mul_assoc,D.split]
  exact (congrArg D.z he).trans (D.coord _ _)

variable (ν : H → Vec d) (T : Vec h →ₗ[F] Vec k) (C : ActionData d h k)
    (ω : H → H → H → Vec k)

structure Input (c : G → G → Vec k) : Prop extends Normal c where
  law : ∀ x y z, diff c x y z = ω (D.π x) (D.π y) (D.π z)
  sq : ∀ z, c (D.j z) (D.j z) = T z
  skew : ∀ x z, c x (D.j z) - c (D.j z) x = C (ν (D.π x)) z

structure Output (t : H → H → Third.Carrier T) : Prop extends Normal t where
  proj : ∀ x y, carrierProj T (t x y) = D.factor x y
  law : ∀ x y z, diff t x y z = carrierInc T (ω x y z + C (ν x) (D.factor y z))

def core (c : G → G → Vec k) (u : G → Third.Carrier T) (x y : G) :=
  carrierInc T (c x y) + u (x*y) - u x - u y - carrierInc T (C (ν (D.π x)) (D.z y))

theorem diff_core (hν : ∀ x y, ν (x*y) = ν x + ν y)
    (c : G → G → Vec k) (u : G → Third.Carrier T) (x y z : G) :
    diff (D.core ν T C c u) x y z =
      carrierInc T (diff c x y z + C (ν (D.π x)) (D.factor (D.π y) (D.π z))) := by
  simp only [diff,core,mul_assoc,map_mul,hν,D.z_mul,map_add,LinearMap.add_apply,map_sub]
  abel

variable {D ν T C ω} {c : G → G → Vec k}

theorem Input.assoc (hc : D.Input ν T C ω c) (x y z : G)
    (he : ω (D.π x) (D.π y) (D.π z) = 0) :
    c x y + c (x*y) z = c y z + c x (y*z) := by
  have hh := (hc.law x y z).trans he
  rwa [diff,sub_eq_zero,sub_eq_iff_eq_add] at hh

theorem Input.on_kernel (hc : D.Input ν T C ω c) (ho : Reduced ω) :
    ∃ l : Vec h → Vec k, l 0 = 0 ∧ ∀ x y,
      c (D.j x) (D.j y) - carrierTwist T x y + l (x+y) = l x + l y := by
  let f (x y : Vec h) := c (D.j x) (D.j y) - carrierTwist T x y
  apply split_diagonal f
  · intro x
    unfold f
    rw [D.zero,hc.left,carrierTwist_zero_left,sub_self]
  · intro x
    simp [f,D.zero,hc.right,carrierTwist_zero_right]
  · intro x y z
    have hh := hc.assoc (D.j x) (D.j y) (D.j z) (by rw [D.ker,ho.left])
    simp only [f,D.add,carrierTwist_add_left,carrierTwist_add_right]
    rw [sub_add_sub_comm,hh]
    abel
  · intro x
    simp only [f,hc.sq,carrierTwist_self,sub_self]

end Chart
end Gruppen2048.Binary.Fourth.Layer
