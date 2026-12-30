module

public import Gruppen2048.QuarticFlatCochain

/-! Faktorensysteme mit fest gewählten Konjugationen auf N.
Das Zentrum von N habe Ordnung zwei. Die Differenz zweier Systeme
ist dann ein gewöhnlicher binärer Kozyklus. -/

@[expose] public section

namespace Gruppen2048.Flat

open Binary Binary.Third
open Binary.Fourth.Flat (Normal normal_bil)

variable {N : Type} [Group N] {n : ℕ}

structure Centre (N : Type) [Group N] where
  bit : F → N
  zero : bit 0 = 1
  plus : ∀ i j, bit (i+j) = bit i * bit j
  inj : Function.Injective bit
  central : ∀ i x, Commute (bit i) x
  full : ∀ u, (∀ x, Commute u x) → ∃ i, bit i = u

namespace Centre

variable (b : Centre N)

theorem mix (x y : N) (i j : F) :
    (x*b.bit i)*(y*b.bit j) = x*y*b.bit (i+j) := by
  rw [b.plus,mul_assoc x,(b.central i (y*b.bit j)).eq]
  rw [mul_assoc,← (b.central i (b.bit j)).eq]
  simp only [mul_assoc]

theorem fixed (g : MulAut N) (i : F) : g (b.bit i) = b.bit i := by
  obtain ⟨j,hj⟩ := b.full (g (b.bit i)) (by
    intro x
    obtain ⟨y,rfl⟩ := g.surjective x
    exact (b.central i y).map g)
  rcases scalar_cases i with rfl|rfl
  · rw [b.zero,map_one]
  rcases scalar_cases j with rfl|rfl
  · rw [b.zero,← map_one g] at hj
    exact (zero_ne_one (b.inj (b.zero.trans (g.injective hj)))).elim
  exact hj.symm

end Centre

structure Factor (α : Vec n → MulAut N) where
  f : Vec n → Vec n → N
  left : ∀ x, f 0 x = 1
  right : ∀ x, f x 0 = 1
  cross : ∀ x y a, α x (α y a) * f x y = f x y * α (x+y) a
  assoc : ∀ x y z, f x y * f (x+y) z = α x (f y z) * f x (y+z)

namespace Factor

variable {α : Vec n → MulAut N} (p q : Factor α) (b : Centre N)

include p in
theorem zero : α 0 = 1 := by
  ext a
  obtain ⟨x,rfl⟩ := (α 0).surjective a
  change α 0 (α 0 x) = α 0 x
  simpa only [p.left,zero_add,mul_one,one_mul] using p.cross 0 0 x

def twist {c : Vec n → Vec n → F} (hc : Normal c) : Factor α where
  f x y := p.f x y * b.bit (c x y)
  left x := by rw [p.left,hc.left,b.zero,one_mul]
  right x := by rw [p.right,hc.right,b.zero,one_mul]
  cross x y a := by
    rw [← mul_assoc,p.cross,mul_assoc,mul_assoc,(b.central _ (α (x+y) a)).eq]
  assoc x y z := by
    rw [map_mul,b.fixed,b.mix,b.mix,hc.assoc,p.assoc]

theorem difference : ∃ c : Vec n → Vec n → F, Normal c ∧
    ∀ x y, q.f x y = p.f x y * b.bit (c x y) := by
  have h (x y : Vec n) : ∃ i, q.f x y = p.f x y * b.bit i := by
    obtain ⟨i,hi⟩ := b.full ((p.f x y)⁻¹ * q.f x y) (by
      intro a
      obtain ⟨v,rfl⟩ := (α (x+y)).surjective a
      have h := p.cross x y v
      change _ * _ = _ * _
      rw [mul_assoc,← q.cross]
      calc _ = (p.f x y)⁻¹ * (α x (α y v) * p.f x y) * (p.f x y)⁻¹ * q.f x y := by group
           _ = _ := by rw [h]; group)
    exact ⟨i,by rw [hi,mul_inv_cancel_left]⟩
  choose c hc using h
  refine ⟨c,⟨fun x => ?_,fun x => ?_,fun x y z => ?_⟩,hc⟩
  · apply b.inj
    simpa only [p.left,q.left,b.zero,one_mul] using (hc 0 x).symm
  · apply b.inj
    simpa only [p.right,q.right,b.zero,one_mul] using (hc x 0).symm
  · have hh := q.assoc x y z
    simp only [hc,map_mul,b.fixed,b.mix,p.assoc] at hh
    exact b.inj (mul_left_cancel hh)

end Factor
end Gruppen2048.Flat
