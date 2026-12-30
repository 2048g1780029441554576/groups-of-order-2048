module

public import Gruppen2048.QuarticFlatSingle

/-! Solve the scalar obstruction on a one-dimensional radical. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Single

open Third

variable {d e : ℕ} {a : Base d e} {j : a.Q → a.Q → F} (b : Single a j)

theorem p_add (x y z) : b.p (x+y) z = b.p x z + b.p y z := by
  simp only [p,cross_split_left,cross_split_right,map_add]
  abel

def mate (y : Vec d) : Covec d := lineAdditive (fun x => b.p x y) fun x z => b.p_add x z y

theorem scalar_square (k : F) : k * k = k := by
  rcases scalar_cases k with rfl|rfl <;> simp

theorem vanishes (hs : b.s = 0) {y} (hy : a.C y = 0) (hn : b.n y = 1)
    {x} (hx : a.C x = 0) : b.q x = 0 := by
  rcases scalar_cases (b.n x) with h|h
  · have he := b.constrain hx hy
    rwa [hn,mul_one,h,hs,zero_add,mul_zero] at he
  have he := b.self hx
  rwa [h,mul_one] at he

theorem of_square (hs : b.s = 1) :
    ∃ m : Covec d, ∀ x, a.C x = 0 → b.q x = m x * m x + b.n x * m x := by
  by_cases h : ∃ y, a.C y = 0 ∧ b.n y = 1
  · obtain ⟨y,hy,hn⟩ := h
    refine ⟨b.mate y, fun x hx => ?_⟩
    rw [scalar_square]
    rcases scalar_cases (b.n x) with he|he
    · have hq := b.constrain hx hy
      rw [hn,mul_one,he,hs,zero_add,mul_one] at hq
      rw [he,zero_mul,add_zero,hq]
      rfl
    have hq := b.self hx
    rw [he,mul_one] at hq
    rw [he,one_mul,tensor_add_self,hq]
  have hn (x) (hx : a.C x = 0) : b.n x = 0 :=
    (scalar_cases _).resolve_right (fun he => h ⟨x,hx,he⟩)
  obtain ⟨m,hm⟩ := a.extend_character b.q fun x y hx hy => by
    have he := b.constrain hx hy
    rw [hn y hy,mul_zero,hn x hx,hs,zero_add,mul_one] at he
    rw [b.polar,← he,add_zero]
  exact ⟨m,fun x hx => by rw [scalar_square,hn x hx,zero_mul,add_zero,hm x hx]⟩

end Gruppen2048.Binary.Fourth.Flat.Base.Single
