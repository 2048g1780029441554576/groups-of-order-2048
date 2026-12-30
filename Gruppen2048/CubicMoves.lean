module

public import Gruppen2048.CubicCount
public import Gruppen2048.CubicCompose
public import Gruppen2048.CubicInverse
public import Gruppen2048.CubicChangeForm
public import Gruppen2048.CubicMotionMap
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! Die Wirkung eines Basiswechsels auf den verbleibenden quadratischen
Parametern. Die Quotienten nach den Scherungen werden für jedes Tripel
einzeln gebildet. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

open Layers Layers.Model

variable {d e h : ℕ}

abbrev Changes3 (d e h : ℕ) := (Vec d ≃ₗ[F] Vec d) × (Vec e ≃ₗ[F] Vec e) × (Vec h ≃ₗ[F] Vec h)

namespace Datum

def Admits (A D : Datum d e h) (g : Changes3 d e h) : Prop :=
  Graded A.base D.base A.s D.s g.1 g.2.1 g.2.2

def Sends (A D : Datum d e h) (g : Changes3 d e h) (a b : Pair d → Vec h) : Prop :=
  ∃ f l, Witness (A.law a) (D.law b) A.s D.s g.1 g.2.1 g.2.2 f l

variable {A D J : Datum d e h} {g k : Changes3 d e h} {a b c : Pair d → Vec h}

theorem Admits.refl (A : Datum d e h) : A.Admits A 1 := Graded.refl _ _

theorem Admits.symm (p : A.Admits D g) : D.Admits A g⁻¹ :=
  Graded.symm p

theorem Admits.trans (p : A.Admits D g) (q : D.Admits J k) : A.Admits J (k*g) :=
  Graded.trans p q

theorem Sends.refl (A : Datum d e h) (a : Pair d → Vec h) : A.Sends A 1 a a :=
  ⟨_,_,Witness.refl _ _⟩

theorem Sends.symm (p : A.Sends D g a b) : D.Sends A g⁻¹ b a := by
  obtain ⟨_,_,hp⟩ := p
  exact ⟨_,_,hp.symm⟩

theorem Sends.trans (p : A.Sends D g a b) (q : D.Sends J k b c) : A.Sends J (k*g) a c := by
  obtain ⟨_,_,hp⟩ := p
  obtain ⟨_,_,hq⟩ := q
  exact ⟨_,_,hp.trans hq⟩

theorem Sends.admits (p : A.Sends D g a b) : A.Admits D g := by
  obtain ⟨_,_,hp⟩ := p
  exact ⟨hp.quad_eq,hp.square_eq,hp.action_eq⟩

theorem Admits.sends (p : A.Admits D g) (a : Pair d → Vec h) :
    ∃ b, A.Sends D g a b := by
  have hp : Graded (A.law a) D.base A.s D.s g.1 g.2.1 g.2.2 :=
    ⟨Graded.quad_eq p,Graded.square_eq p,Graded.action_eq p⟩
  obtain ⟨f,l,m⟩ := hp.comparison
  obtain ⟨z,hz,_⟩ := m.offset (A.over a) D.over_base
  let b := changeColumns g.1 (LinearEquiv.refl F _) z
  refine ⟨b,f,l,⟨⟨hp.quad_eq,hp.square_eq,hp.action_eq⟩,m.inc_eq,m.proj_eq,m.zero,
    m.cross_eq,?_⟩⟩
  intro x
  have he : diag b (g.1 x) = diag z x := changeColumns_diag g.1 (LinearEquiv.refl F _) z x
  rw [hz,shifted_diag D.kernel,he]
  abel

abbrev space (A : Datum d e h) :=
  (Pair d → Vec h) ⧸ LinearMap.range (motionMap A.s A.S A.B)

def point (A : Datum d e h) (a : Pair d → Vec h) : A.space := Submodule.Quotient.mk a

theorem point_onto (A : Datum d e h) : Function.Surjective A.point :=
  Submodule.Quotient.mk_surjective _

theorem point_eq (A : Datum d e h) (a b : Pair d → Vec h) :
    A.point a = A.point b ↔ A.Sends A 1 a b := by
  unfold point
  rw [Submodule.Quotient.eq, motion_mem]
  exact (shifted_iff A.over_base a b).symm

theorem Sends.target_unique (p : A.Sends D g a b) (q : A.Sends D g a c) :
    D.point b = D.point c := by
  apply (D.point_eq b c).mpr
  simpa only [mul_inv_cancel] using p.symm.trans q

end Datum

end Gruppen2048.Binary.Third
