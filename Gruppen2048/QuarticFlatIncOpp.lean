module

public import Gruppen2048.QuarticFlatIncMove

/-! Companion choices for a fixed nonzero vector. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Incidence

open Third Third.Pairing

variable {V : Type} [AddCommGroup V] [Module F V] [Finite V]
    {D : V →ₗ[F] V} {x y : V}

abbrev Flag (D : V →ₗ[F] V) (x : V) := Σ J : Through D x, Opp J.val.val x

def other (z : Flag D x) := z.2.val

theorem flag_inj (hx : x ≠ 0) : Function.Injective (other (D := D) (x := x)) := by
  rintro ⟨J,y⟩ ⟨K,z⟩ (h : y.val = z.val)
  have he : J = K := by
    apply Subtype.ext
    apply Subtype.ext
    rw [← pair_eq hx J.property y.property.1 y.property.2.1 y.property.2.2,h]
    exact pair_eq hx K.property z.property.1 z.property.2.1 z.property.2.2
  subst K
  rw [show y = z from Subtype.ext h]

theorem flag_exists (hx : x ≠ 0) (hd : D x = 0) (hy : y ≠ 0) (he : y ≠ x)
    (h : D y = 0 ∨ D y = x) : ∃ z : Flag D x, other z = y := by
  have h₁ : D x ∈ Submodule.span F ({x,y} : Set V) := hd.symm ▸ zero_mem _
  have h₂ : D y ∈ Submodule.span F ({x,y} : Set V) := by
    rcases h with e|e
    · rw [e]; exact zero_mem _
    rw [e]; exact planeBasis_mem_left _ _
  exact ⟨⟨⟨makePlane hx hy he h₁ h₂,planeBasis_mem_left _ _⟩,_,planeBasis_mem_right _ _,hy,he⟩,rfl⟩

theorem flag_mark (r : Regular D) (hx : x ≠ 0) (hd : D x = 0) (z : Flag D x)
    (hn : D (other z) ≠ 0) : D (other z) = x := by
  let y := other z
  have hy : y ∈ z.1.val.val := z.2.property.1
  rcases pair_mem hx z.1.property hy z.2.property.2.1 z.2.property.2.2
      (z.1.val.property.2 _ hy) with e|e|e|e
  · exact (hn e).elim
  · exact e
  · exact (z.2.property.2.1 (r _ e)).elim
  exact (hn (r (D y) (by rw [e,map_add,hd,zero_add,e]))).elim

theorem degree_four (hx : x ≠ 0) (hd : D x = 0) (z : Flag D x)
    (h : D (other z) = 0) : degree z.1.val = 4 := by
  have hl : z.1.val.val ≤ LinearMap.ker D := by
    rw [← pair_eq hx z.1.property z.2.property.1 z.2.property.2.1 z.2.property.2.2]
    exact planeBasis_span_le hd h
  rw [degree,inf_eq_left.mpr hl,plane_card]

theorem opp_fixed (hx : x ≠ 0) (hd : D x = 0) :
    Nat.card {z : Flag D x // D (other z) = 0} = Nat.card (LinearMap.ker D) - 2 := by
  let p : {z : Flag D x // D (other z) = 0} → Opp (LinearMap.ker D) x :=
    fun z => ⟨other z.val,z.property,z.val.2.property.2⟩
  have hb : Function.Bijective p := by
    refine ⟨fun _ _ h => Subtype.ext (flag_inj hx (congrArg Subtype.val h)),?_⟩
    rintro ⟨y,h,hy,he⟩
    obtain ⟨z,hz⟩ := flag_exists hx hd hy he (Or.inl h)
    exact ⟨⟨z,by rw [hz]; exact h⟩,Subtype.ext hz⟩
  rw [Nat.card_congr (Equiv.ofBijective p hb),← opp_card hx (show x ∈ LinearMap.ker D from hd)]
  omega

theorem opp_skew (r : Regular D) (hx : x ≠ 0) (hd : D x = 0) :
    Nat.card {z : Flag D x // D (other z) ≠ 0} = Nat.card {y // D y = x} := by
  let p : {z : Flag D x // D (other z) ≠ 0} → {y // D y = x} :=
    fun z => ⟨other z.val,flag_mark r hx hd z.val z.property⟩
  have hb : Function.Bijective p := by
    refine ⟨fun _ _ h => Subtype.ext (flag_inj hx (congrArg Subtype.val h)),?_⟩
    rintro ⟨y,h⟩
    have hy : y ≠ 0 := by rintro rfl; exact hx (h.symm.trans (map_zero D))
    have he : y ≠ x := fun e => hx (h.symm.trans ((congrArg D e).trans hd))
    obtain ⟨z,hz⟩ := flag_exists hx hd hy he (Or.inr h)
    exact ⟨⟨z,by rw [hz,h]; exact hx⟩,Subtype.ext hz⟩
  exact Nat.card_congr (Equiv.ofBijective p hb)

end Gruppen2048.Binary.Fourth.Flat.Incidence
