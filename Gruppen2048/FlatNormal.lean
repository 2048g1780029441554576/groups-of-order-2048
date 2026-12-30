module

public import Gruppen2048.FlatPowers

/-! Eindeutige Normalform w^i r^j z^k im Kern für alle Schwanzlängen.
Die drei Exponentengrenzen sind 2^(n/2), 2^((n-1)/2) und 4. -/

@[expose] public section

namespace Gruppen2048.Flat

open scoped commutatorElement
open Binary Chain PC

variable {G : Type} [Group G] {n i : ℕ}

theorem Tower.size (p : Tower G n) (hi : 2 ≤ i) (hn : i ≤ n) :
    Nat.card (series G i) = 2 ^ (n-i) := by
  induction hn using Nat.decreasingInduction with
  | self => rw [p.stop,Subgroup.card_bot,Nat.sub_self,pow_zero]
  | of_succ j hj ih =>
    rw [show n-j = n-(j+1)+1 by omega,pow_succ,← ih (by omega)]
    exact p.line j hi hj

abbrev Box (n : ℕ) := Fin (2^(n/2)) × Fin (2^((n-1)/2)) × Fin 4

namespace Frame

variable (p : Frame G n)

def word (v : Box n) : p.core :=
  ⟨p.w^v.1.val * p.r^v.2.1.val * p.z^v.2.2.val,
    p.core.mul_mem (p.core.mul_mem (p.core.pow_mem (p.core_le p.hw) _)
      (p.core.pow_mem (p.core_le (series_antitone (by decide : 1 ≤ 2) p.hr)) _))
      (p.core.pow_mem p.z_mem _)⟩

theorem box_card (he : Nat.card (series G 1) = Nat.card (series G 2) * 4) :
    Nat.card (Box n) = Nat.card p.core := by
  have := p.long
  simp only [Box,Nat.card_prod,Nat.card_fin,p.size_core,he,p.toTower.size le_rfl (by omega)]
  rw [← mul_assoc,← mul_assoc,← pow_add,← pow_succ',show n/2+(n-1)/2 = n-2+1 by omega]

variable [Finite G]

theorem word_surjective (he : Nat.card (series G 1) = Nat.card (series G 2) * 4) :
    Function.Surjective p.word := by
  intro x
  obtain ⟨y,k,hy,hk,hx⟩ := p.split_z x.property
  obtain ⟨u,l,hu,ha,hl,hy'⟩ := p.split_a hy
  obtain ⟨v,m,hv,hm,hu'⟩ := p.split_b he hu ha
  obtain ⟨a,b,hv'⟩ := p.powers hv
  obtain ⟨j,hj⟩ := bounded_power b (by positivity) p.order_r
  obtain ⟨i,hi⟩ := bounded_power ((m : ℤ)+2*a) (by positivity) p.order_w
  refine ⟨(i,j,⟨2*l+k,by omega⟩),Subtype.ext ?_⟩
  change p.w^i.val * p.r^j.val * p.z^(2*l+k) = x.val
  rw [hi,hj,hx,hy',hu',← hv',zpow_add,zpow_natCast,zpow_mul,zpow_ofNat,
    pow_add,pow_mul]
  simp only [mul_assoc]

theorem word_bijective (he : Nat.card (series G 1) = Nat.card (series G 2) * 4) :
    Function.Bijective p.word :=
  (Nat.bijective_iff_surjective_and_card _).mpr ⟨p.word_surjective he,p.box_card he⟩

noncomputable def normalForm (he : Nat.card (series G 1) = Nat.card (series G 2) * 4) :
    Box n ≃ p.core :=
  Equiv.ofBijective p.word (p.word_bijective he)

end Frame
end Gruppen2048.Flat
