module

public import Gruppen2048.QuarticFlatIncOpp

/-! The weighted number of stable planes through a nonzero vector. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Incidence

open Third Third.Pairing

variable {V : Type} [AddCommGroup V] [Module F V] [Finite V]
    {D : V →ₗ[F] V} {x y : V}

open scoped Classical

abbrev root (D : V →ₗ[F] V) := LinearMap.ker D ⊓ LinearMap.range D

noncomputable def test (S : Submodule F V) (x : V) (a : ℕ) := if x ∈ S then a else 0

omit [Finite V] in
theorem fiber_size {W : Type} [AddCommGroup W] [Module F W] (T : V →ₗ[F] W) {b : W}
    (h : b ∈ LinearMap.range T) : Nat.card {v // T v = b} = Nat.card (LinearMap.ker T) := by
  obtain ⟨y,rfl⟩ := h
  let e : {v // T v = T y} ≃ LinearMap.ker T := {
    toFun v := ⟨v.val-y,by rw [LinearMap.mem_ker,map_sub,v.property,sub_self]⟩
    invFun v := ⟨v.val+y,by rw [map_add,LinearMap.mem_ker.mp v.property,zero_add]⟩
    left_inv v := Subtype.ext (sub_add_cancel _ _)
    right_inv v := Subtype.ext (add_sub_cancel_right _ _) }
  exact Nat.card_congr e

theorem through_fixed (r : Regular D) (w : ℕ → ℕ) (hx : x ≠ 0) (hd : D x = 0) :
    throughSum D w x * 2 = (Nat.card (LinearMap.ker D) - 2) * w 4 +
      test (root D) x (Nat.card (LinearMap.ker D) * w 2) := by
  let f (z : Flag D x) := w (degree z.1.val)
  have he : tally f = throughSum D w x * 2 := by
    rw [tally_sigma,throughSum,← tally_mul]
    apply tally_congr
    intro J
    have hc := opp_card hx J.property
    rw [plane_card] at hc
    rw [show (fun t : Opp J.val.val x => f ⟨J,t⟩) = fun _ => w (degree J.val) from rfl,
      tally_const,show Nat.card (Opp J.val.val x) = 2 by omega,mul_comm]
  rw [← he,tally_split (fun z => D (other z) = 0)]
  congr 1
  · rw [tally_congr (f := fun z : {z : Flag D x // D (other z) = 0} => f z.val) (g := fun _ => w 4) (fun z => congrArg w (degree_four hx hd z.val z.property)),
      tally_const,opp_fixed hx hd]
  rw [tally_congr (f := fun z : {z : Flag D x // D (other z) ≠ 0} => f z.val) (g := fun _ => w 2) (fun z => congrArg w
    (degree_two z.val.2.property.1 z.property (by
      change D (D (other z.val)) = 0
      rw [flag_mark r hx hd z.val z.property,hd]) r)),tally_const,opp_skew r hx hd,test]
  by_cases h : x ∈ LinearMap.range D
  · rw [ite_eq_left (show x ∈ root D from ⟨hd,h⟩),fiber_size D h]
  have hi : IsEmpty {y // D y = x} := ⟨fun y => h ⟨_,y.property⟩⟩
  rw [ite_eq_right (show x ∉ root D from fun e => h e.2),Nat.card_of_isEmpty,zero_mul]

theorem through (r : Regular D) (w : ℕ → ℕ) (hx : x ≠ 0) :
    throughSum D w x * 2 + test (LinearMap.ker D) x (2*w 2) =
      test (LinearMap.ker D) x ((Nat.card (LinearMap.ker D) - 2) * w 4) +
      test (root D) x (Nat.card (LinearMap.ker D) * w 2) +
      test (LinearMap.ker (square D)) x (2*w 2) + test (LinearMap.ker (cycle D)) x (2*w 1) := by
  by_cases hd : D x = 0
  · have hc : x ∉ LinearMap.ker (cycle D) := by
      rw [cycle_iff,hd,map_zero,add_zero]
      exact Ne.symm hx
    have h : x ∈ LinearMap.ker D := hd
    have h' : x ∈ LinearMap.ker (square D) := by
      change D (D x) = 0
      rw [hd,map_zero]
    rw [through_fixed r w hx hd]
    simp only [test,ite_eq_left h,ite_eq_left h',ite_eq_right hc,add_zero]
  have h : x ∉ LinearMap.ker D := hd
  have hn : x ∉ root D := fun e => h e.1
  rw [through_move r w hd]
  simp only [test,ite_eq_right h,ite_eq_right hn,cycle_iff,show x ∈ LinearMap.ker (square D) ↔
    D (D x) = 0 from Iff.rfl,zero_add,add_zero,mul_add,mul_ite,mul_zero,mul_comm _ 2]

end Gruppen2048.Binary.Fourth.Flat.Incidence
