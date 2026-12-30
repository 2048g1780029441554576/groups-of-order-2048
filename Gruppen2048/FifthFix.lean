module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Fixpunkte einer additiven Wirkung als Rang, und das Aussieben der zulässigen Klassen. -/

@[expose] public section

namespace Gruppen2048.Fifth

/-- Fixpunkte eines Endomorphismus: Ordnung durch Ordnung des Bildes von T - 1. -/
theorem fixed_card {X : Type*} [AddCommGroup X] (T : X →+ X) :
    Nat.card {x // T x = x} * Nat.card (T - AddMonoidHom.id X).range = Nat.card X := by
  have h := (T - AddMonoidHom.id X).ker.card_mul_index
  rw [AddSubgroup.index_ker] at h
  rw [← h]
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by
    rw [AddMonoidHom.mem_ker,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,sub_eq_zero])

/-- Fixpunkte auf dem Quotienten M/B, ausgedrückt durch zwei Ordnungen in M selbst:
Anzahl mal Ordnung von (T-1)M + B ist die Ordnung von M. -/
theorem fixed_quotient {M : Type*} [AddCommGroup M] [Finite M] (B : AddSubgroup M) (T : M →+ M)
    (hB : B ≤ B.comap T) :
    Nat.card {x : M ⧸ B // QuotientAddGroup.map B B T hB x = x} *
      Nat.card ((T - AddMonoidHom.id M).range ⊔ B : AddSubgroup M) = Nat.card M := by
  set q := QuotientAddGroup.map B B T hB
  set H := (T - AddMonoidHom.id M).range ⊔ B
  let g : H →+ M ⧸ B := (QuotientAddGroup.mk' B).comp H.subtype
  have hr : g.range = (q - AddMonoidHom.id (M ⧸ B)).range := by
    ext z
    constructor
    · rintro ⟨⟨x,hx⟩,rfl⟩
      obtain ⟨_,⟨a,rfl⟩,b,hb,rfl⟩ := AddSubgroup.mem_sup.mp hx
      refine ⟨QuotientAddGroup.mk' B a,?_⟩
      have hb0 : QuotientAddGroup.mk' B b = 0 := (QuotientAddGroup.eq_zero_iff b).mpr hb
      change QuotientAddGroup.mk' B (T a) - QuotientAddGroup.mk' B a =
        QuotientAddGroup.mk' B ((T a - a) + b)
      rw [map_add,hb0,add_zero,map_sub]
    · rintro ⟨y,rfl⟩
      obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective B y
      refine ⟨⟨T a - a,AddSubgroup.mem_sup_left ⟨a,rfl⟩⟩,?_⟩
      change QuotientAddGroup.mk' B (T a - a) = _
      rw [map_sub]
      rfl
  have hk : g.ker = B.addSubgroupOf H := by
    ext x
    exact QuotientAddGroup.eq_zero_iff _
  have h1 := g.ker.card_mul_index
  rw [AddSubgroup.index_ker,hr,hk,
    Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe (le_sup_right : B ≤ H)).toEquiv] at h1
  have h2 := fixed_card q
  have h3 := B.card_mul_index
  rw [AddSubgroup.index_eq_card,← h2] at h3
  rw [← h3,← h1]
  ring

/-- Zwei Funktionale: genau die Elemente, auf denen keines der drei
nichttrivialen Funktionale verschwindet, werden mit Gewicht 1 gezählt. -/
theorem sieve_two {X W : Type*} [Fintype X] [DecidableEq W] [AddCommGroup W]
    (a b : X → W) :
    ((Finset.univ.filter fun x => a x ≠ 0 ∧ b x ≠ 0 ∧ a x + b x ≠ 0).card : ℤ) =
      Fintype.card X - (Finset.univ.filter fun x => a x = 0).card
        - (Finset.univ.filter fun x => b x = 0).card
        - (Finset.univ.filter fun x => a x + b x = 0).card
        + 2 * (Finset.univ.filter fun x => a x = 0 ∧ b x = 0).card := by
  have h (x : X) : (if a x ≠ 0 ∧ b x ≠ 0 ∧ a x + b x ≠ 0 then (1 : ℤ) else 0) =
      1 - (if a x = 0 then 1 else 0) - (if b x = 0 then 1 else 0)
        - (if a x + b x = 0 then 1 else 0) + 2 * (if a x = 0 ∧ b x = 0 then 1 else 0) := by
    by_cases ha : a x = 0 <;> by_cases hb : b x = 0
    · simp [ha,hb]
    · simp [ha,hb]
    · simp [ha,hb]
    · by_cases hc : a x + b x = 0 <;> simp [ha,hb,hc]
  have hs := Finset.sum_congr (rfl : (Finset.univ : Finset X) = Finset.univ) fun x _ => h x
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at hs
  simpa only [Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] using hs

end Gruppen2048.Fifth
