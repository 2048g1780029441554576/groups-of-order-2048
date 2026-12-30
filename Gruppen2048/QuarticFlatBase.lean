module

public import Gruppen2048.QuarticFlatCochain

/-! A class-two quotient and a nonzero binary character. The last two coordinates are exchanged by the outer coset. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat

open Third

structure Base (d e : ℕ) where
  S : Family d e
  C : Covec d
  nz : C ≠ 0

namespace Base

variable {d e : ℕ} {a : Base d e} {G H : Type} [Group G] [Group H]

abbrev Q (a : Base d e) := Twist a.S

def c (a : Base d e) (x : a.Q) := a.C x.2

theorem mul (a : Base d e) (x y : a.Q) : a.c (x*y) = a.c x + a.c y := map_add a.C _ _

theorem one (a : Base d e) : a.c 1 = 0 := map_zero a.C

theorem inv (a : Base d e) (x) : a.c x⁻¹ = a.c x := rfl

theorem cosets (a : Base d e) : ∃ w : F → a.Q, w 0 = 1 ∧ ∀ b, a.c (w b) = b := by
  obtain ⟨x,hx⟩ : ∃ x, a.C x = 1 := by
    by_contra! h
    exact a.nz (LinearMap.ext fun v => (scalar_cases _).resolve_right (h v))
  refine ⟨fun b => (0,b • x),?_,fun b => ?_⟩
  · dsimp only; rw [zero_smul]; rfl
  · change a.C (b • x) = b
    rw [map_smul,hx,smul_eq_mul,mul_one]

structure Projection (a : Base d e) (G : Type) [Group G] where
  p : G →* a.Q
  surj : Function.Surjective p
  z : F → F → G
  ker : ∀ i j, p (z i j) = 1
  cover : ∀ u, p u = 1 → ∃ i j, u = z i j
  inj : ∀ {i j k t}, z i j = z k t → i = k ∧ j = t
  add : ∀ i j k t, z i j * z k t = z (i+k) (j+t)
  flip : ∀ x i j, x * z i j = z i (j + a.c (p x) * i) * x

namespace Projection

variable (b : Projection a G)

theorem identity : b.z 0 0 = 1 :=
  mul_right_cancel (b := b.z 0 0) (by rw [b.add,zero_add,one_mul])

theorem square (i j) : b.z i j ^ 2 = 1 := by
  rw [sq,b.add,tensor_add_self,tensor_add_self,b.identity]

theorem fibres {x y : G} (h : b.p x = b.p y) : ∃ i j, x = b.z i j * y := by
  obtain ⟨i,j,h'⟩ := b.cover (x*y⁻¹) (by rw [map_mul,map_inv,h,mul_inv_cancel])
  exact ⟨i,j,mul_inv_eq_iff_eq_mul.mp h'⟩

theorem add_right (i j k t) (u : G) : b.z i j * (b.z k t * u) = b.z (i+k) (j+t) * u := by
  rw [← mul_assoc,b.add]

theorem pass (x : G) (hx : a.c (b.p x) = 0) (i j) (u : G) :
    x * (b.z i j * u) = b.z i j * (x*u) := by
  rw [← mul_assoc,b.flip,hx,zero_mul,add_zero,mul_assoc]

theorem section_exists : ∃ f : a.Q → G, f 1 = 1 ∧ ∀ x, b.p (f x) = x := by
  classical
  exact ⟨fun x => if x = 1 then 1 else (b.surj x).choose,by simp,
    fun x => by dsimp only; split <;> [simp_all; exact (b.surj x).choose_spec]⟩

end Projection

def Law (a : Base d e) (j : a.Q → a.Q → F) : Prop :=
  (∀ x, a.c x = 0 → j 1 x = 0) ∧ (∀ x, a.c x = 0 → j x 1 = 0) ∧
  ∀ x y z, a.c x = 0 → a.c y = 0 → a.c z = 0 → j x y + j (x*y) z = j y z + j x (y*z)

structure Reads (b : Projection a G) (j : a.Q → a.Q → F) where
  f : a.Q → G
  one : f 1 = 1
  proj : ∀ x, b.p (f x) = x
  mul : ∀ x y, a.c x = 0 → a.c y = 0 → ∃ z, f x * f y = b.z z (j x y) * f (x*y)

theorem Projection.read (b : Projection a G) : ∃ j, Nonempty (Reads b j) := by
  obtain ⟨f,h1,hp⟩ := b.section_exists
  have he (x y) := b.fibres (x := f x * f y) (y := f (x*y)) (by rw [map_mul,hp,hp,hp])
  choose k j h using he
  exact ⟨j,⟨⟨f,h1,hp,fun x y _ _ => ⟨k x y,h x y⟩⟩⟩⟩

theorem Reads.law {b : Projection a G} {j} (r : Reads b j) : a.Law j := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨_,h⟩ := r.mul 1 x a.one hx
    rw [r.one,one_mul,one_mul] at h
    exact (b.inj ((mul_right_cancel (h.symm.trans (one_mul _).symm)).trans b.identity.symm)).2
  · intro x hx
    obtain ⟨_,h⟩ := r.mul x 1 hx a.one
    rw [r.one,mul_one,mul_one] at h
    exact (b.inj ((mul_right_cancel (h.symm.trans (one_mul _).symm)).trans b.identity.symm)).2
  · intro x y z hx hy hz
    obtain ⟨_,h⟩ := r.mul x y hx hy
    obtain ⟨_,k⟩ := r.mul y z hy hz
    obtain ⟨_,l⟩ := r.mul (x*y) z (by rw [a.mul,hx,hy,zero_add]) hz
    obtain ⟨_,m⟩ := r.mul x (y*z) hx (by rw [a.mul,hy,hz,zero_add])
    have hh := mul_assoc (r.f x) (r.f y) (r.f z)
    rw [h,k,mul_assoc,l,b.pass (r.f x) (by rw [r.proj,hx]),m,b.add_right,b.add_right,mul_assoc x] at hh
    exact (b.inj (mul_right_cancel hh)).2

end Gruppen2048.Binary.Fourth.Flat.Base
