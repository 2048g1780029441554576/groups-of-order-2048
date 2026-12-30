module

public import Gruppen2048.FlatCore

/-! Die Potenzen der beiden Erzeuger von P₂ und die drei äußeren Bits
der Normalform. -/

@[expose] public section

namespace Gruppen2048.Flat

open scoped commutatorElement
open Binary Chain PC

variable {G : Type} [Group G] {n i : ℕ} {x y : G}

def grid (h : Commute x y) : Subgroup G where
  carrier := {g | ∃ a b : ℤ, x^a * y^b = g}
  one_mem' := ⟨0,0,by simp⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    refine ⟨a+c,b+d,?_⟩
    rw [zpow_add,zpow_add,mul_assoc,← mul_assoc (x^c),(h.zpow_zpow c b).eq]
    simp only [mul_assoc]
  inv_mem' := by
    rintro _ ⟨a,b,rfl⟩
    exact ⟨-a,-b,by rw [mul_inv_rev,← zpow_neg,← zpow_neg,(h.zpow_zpow _ _).eq]⟩

theorem bounded_power (a : ℤ) (hi : 0 < i) (hx : x^i = 1) :
    ∃ k : Fin i, x^k.val = x^a := by
  have hn := Int.emod_nonneg a (by omega : (i : ℤ) ≠ 0)
  have hl := Int.emod_lt_of_pos a (by omega : (0 : ℤ) < i)
  refine ⟨⟨(a%i).toNat,by omega⟩,?_⟩
  change x^(a%i).toNat = _
  rw [zpow_eq_zpow_emod' a hx,← Int.toNat_of_nonneg hn,zpow_natCast,Int.toNat_natCast]

namespace Frame

variable [Finite G] (p : Frame G n)

theorem powers (hx : x ∈ series G 2) : ∃ a b : ℤ, (p.w^2)^a * p.r^b = x := by
  apply (show series G 2 ≤ grid p.pair from ?_) hx
  exact p.toTower.span le_rfl _ p.hr p.nr p.hs p.ns
    ⟨0,1,by simp⟩ ⟨1,0,by simp⟩

include p in
omit [Finite G] in
theorem power_end (hi : 2 ≤ i) (hx : x ∈ series G i) (k : ℕ) :
    x^(2^k) ∈ series G (i+2*k) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ,pow_mul,show i+2*(k+1) = i+2*k+2 by omega]
    exact p.s.later (by omega : 2 ≤ i+2*k) _ ih

omit [Finite G] in
theorem order_r : p.r ^ (2^((n-1)/2)) = 1 := by
  have := p.long
  have hh := p.power_end le_rfl p.hr ((n-1)/2)
  rw [p.toTower.done (by omega)] at hh
  exact hh

theorem order_w : p.w ^ (2^(n/2)) = 1 := by
  have := p.long
  have hh := p.power_end (by decide : 2 ≤ 3) p.hs (n/2-1)
  rw [p.toTower.done (by omega),← pow_mul,← pow_succ',show n/2-1+1 = n/2 by omega] at hh
  exact hh

omit [Finite G] in
theorem split_z (hx : x ∈ p.core) :
    ∃ (u : G) (k : ℕ), u ∈ series G 1 ∧ k < 2 ∧ x = u * p.z ^ k := by
  rcases p.cosets hx with h|h
  · have hh := mul_mem h (inv_mem (Binary.sq_mem p.z))
    rw [sq,mul_inv_rev,← mul_assoc,mul_inv_cancel_right] at hh
    exact ⟨_,1,hh,by decide,by rw [pow_one,inv_mul_cancel_right]⟩
  exact ⟨x,0,h,by decide,by simp⟩

theorem split_a (hx : x ∈ series G 1) :
    ∃ (u : G) (k : ℕ), u ∈ series G 1 ∧ p.toAxes.a u = 0 ∧ k < 2 ∧
      x = u * (p.z^2)^k := by
  rcases casesF (p.toAxes.a x) with h|h
  · exact ⟨x,0,hx,h,by decide,by simp⟩
  have hz := Binary.sq_mem p.z
  have hh := mul_mem hx (inv_mem hz)
  refine ⟨_,1,hh,?_,by decide,by rw [pow_one,inv_mul_cancel_right]⟩
  have ht := p.toAxes.a_mul hh hz
  rw [inv_mul_cancel_right,h,p.toAxes.a_z] at ht
  exact add_right_cancel (ht.symm.trans (zero_add _).symm)

theorem split_b (he : Nat.card (series G 1) = Nat.card (series G 2) * 4)
    (hx : x ∈ series G 1) (ha : p.toAxes.a x = 0) :
    ∃ (u : G) (k : ℕ), u ∈ series G 2 ∧ k < 2 ∧ x = p.w^k * u := by
  rcases casesF (p.toAxes.b x) with h|h
  · exact ⟨x,0,p.plane_zero he hx ha h,by decide,by simp⟩
  have hh := mul_mem (inv_mem p.hw) hx
  refine ⟨_,1,p.plane_zero he hh ?_ ?_,by decide,by rw [pow_one,mul_inv_cancel_left]⟩
  · have ht := p.toAxes.a_mul p.hw hh
    rw [mul_inv_cancel_left,ha,p.aw,zero_add] at ht
    exact ht.symm
  · have ht := p.toAxes.b_mul p.hw hh
    rw [mul_inv_cancel_left,h,p.bw] at ht
    exact add_left_cancel (ht.symm.trans (add_zero _).symm)

end Frame
end Gruppen2048.Flat
