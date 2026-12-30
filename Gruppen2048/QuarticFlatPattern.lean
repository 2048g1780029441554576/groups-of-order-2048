module

public import Gruppen2048.QuarticFlatAllowed

/-! Realization of a middle quadratic form and a mark on a radical line. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat

open Third

variable {d e : ℕ}

theorem Normal.diagonal {c : Vec e → Vec e → F} (h : Normal c) (u v) :
    c (u+v) (u+v) = c u u + c v v + (c u v + c v u) := by
  have h1 := h.assoc u v (u+v)
  have h2 := h.assoc v u v
  have h3 := h.assoc u v v
  rw [← add_assoc v u v,add_comm v u,add_assoc u v v,twice,add_zero] at h1
  rw [add_comm v u] at h2
  rw [twice,h.right] at h3
  linear_combination (norm := ring_nf) h1 - h2 + h3
  simp [show (4 : F) = 0 by decide +kernel]

namespace Base

variable {a : Base d e} {j : a.Q → a.Q → F}

structure Pattern (a : Base d e) where
  r : Vec e
  l : Covec e
  c : Vec e → Vec e → F
  n : Covec d
  lr : l r = 1
  normal : Normal c
  active : ∃ u v, c u v ≠ c v u
  radical : ∀ v, c r v = c v r
  axis : ∀ v, a.C v = 0 → quad a.S v = 0 ∨ quad a.S v = r
  allowed : a.Allowed l (c r r) n

def Single.pattern (b : Single a j) (hn : a.Strong j) : Pattern a where
  r := b.r
  l := b.L
  c u v := j (firstFactor a.S u) (firstFactor a.S v)
  n := b.n
  lr := b.lr
  normal := b.law.middle
  active := by
    obtain ⟨x,hx,y,hy,he⟩ := hn
    exact ⟨x.1,y.1,by rw [fst_of_first hx,fst_of_first hy]; exact he⟩
  radical v := add_right_cancel ((b.middle_killed v).trans (tensor_add_self _).symm)
  axis := b.axis
  allowed := b.allowed

namespace Pattern

variable (b : Pattern a)

def Realizes (b : Pattern a) (j : a.Q → a.Q → F) : Prop :=
  a.Law j ∧ (∀ v, a.middleSquare j v = b.c v v) ∧
    ∀ x, a.c x = 0 → a.mix j b.r x = b.n x.2

theorem Realizes.strong {b : Pattern a} (h : b.Realizes j) : a.Strong j := by
  obtain ⟨u,v,hu⟩ := b.active
  refine ⟨_,a.first u,_,a.first v,fun he => ?_⟩
  have hh := pair_middleSquare h.1 u v
  rw [h.2.1,h.2.1,h.2.1,b.normal.diagonal] at hh
  have hz := add_left_cancel hh
  rw [pair,skewBit,he,tensor_add_self] at hz
  exact hu (add_right_cancel (hz.trans (tensor_add_self _).symm))

def Realizes.single {b : Pattern a} (h : b.Realizes j) : Single a j :=
  ⟨h.1,b.r,b.n,b.l,b.lr,b.axis,h.2.2⟩

theorem realize : ∃ j, b.Realizes j := by
  obtain ⟨k,hk,h0,he⟩ := radical_cocycle b.allowed
  obtain ⟨p,hp,hv,hm⟩ := a.clear_exists b.r b.l b.lr b.axis
  have hl : a.Law (fun x y => b.c (p x) (p y)) := by
    refine ⟨fun x _ => ?_,fun x _ => ?_,fun x y z hx hy hz => ?_⟩
    · dsimp only; rw [hp,b.normal.left]
    · dsimp only; rw [hp,b.normal.right]
    · dsimp only; rw [hm _ _ hx hy,hm _ _ hy hz,b.normal.assoc]
  refine ⟨_,hl.add hk,fun v => ?_,fun x hx => ?_⟩
  · simp only [middleSquare,hv,h0]
    rcases scalar_cases (b.l v) with h|h
    · rw [h,zero_smul,add_zero,zero_mul,mul_zero,add_zero]
    rw [h,one_smul,one_mul,mul_one,b.normal.diagonal,b.radical v,tensor_add_self,add_zero,
      add_assoc,tensor_add_self,add_zero]
  · have hu := he b.r x hx
    rw [b.lr,one_mul] at hu
    simp only [mix,skewBit,hv,b.lr,one_smul,twice,b.normal.left,b.normal.right,zero_add]
    exact hu

end Pattern
end Base

end Gruppen2048.Binary.Fourth.Flat
