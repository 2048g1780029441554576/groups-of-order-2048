module

public import Gruppen2048.QuarticAffine

/-! Fubini mit der *ganzen* Gruppe der Restscherungen. Die Identität
ist in ℕ kreuzmultipliziert, daher gilt sie auch für r > m und für
nichttreue Wirkung. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Interval

variable {T W : Type} [AddCommGroup T] [Module F T] [Module.Finite F T]
    [AddCommGroup W] [Module F W] [Module.Finite F W]

open scoped Classical in
noncomputable def solutions (n : ℕ) (D : T →ₗ[F] W) (b : W) :=
  if b ∈ LinearMap.range D then 2^(n - Module.finrank F (LinearMap.range D)) else 0

def translateFibre (D : T →ₗ[F] W) (x : T) :
    LinearMap.ker D ≃ {t : T // D t = D x} where
  toFun z := ⟨z.val+x,by rw [map_add,LinearMap.mem_ker.mp z.property,zero_add]⟩
  invFun y := ⟨y.val-x,LinearMap.mem_ker.mpr (by rw [map_sub,y.property,sub_self])⟩
  left_inv z := Subtype.ext (add_sub_cancel_right _ _)
  right_inv y := Subtype.ext (sub_add_cancel _ _)

omit [Module.Finite F W] in
theorem linear_solutions (D : T →ₗ[F] W) (b : W) :
    solutions (Module.finrank F T) D b = Nat.card {t : T // D t = b} := by
  unfold solutions
  split
  next hb =>
    obtain ⟨x,rfl⟩ := hb
    rw [← Nat.card_congr (translateFibre D x),card_eq_two_pow_finrank,
      ← LinearMap.finrank_range_add_finrank_ker D,Nat.add_sub_cancel_left]
  next hb =>
    have : IsEmpty {t : T // D t = b} := ⟨fun z => hb ⟨z.val,z.property⟩⟩
    exact Nat.card_of_isEmpty.symm

theorem swap_power (D : T →ₗ[F] W) (b : W) :
    2^Module.finrank F T * solutions (Module.finrank F W) D b =
      2^Module.finrank F W * Nat.card {t : T // D t = b} := by
  rw [← linear_solutions]
  unfold solutions
  split
  · rw [← pow_add,← pow_add]
    have h1 := LinearMap.finrank_range_le D
    have h2 := Submodule.finrank_le (LinearMap.range D)
    congr 1
    omega
  · simp

variable {S : Type} [Fintype S] (R : S → T →ₗ[F] W) (L : S → W)

theorem fubini [Finite T] :
    2^Module.finrank F T * (∑ s, solutions (Module.finrank F W) (R s) (L s)) =
      2^Module.finrank F W * Nat.card {p : S × T // R p.1 p.2 = L p.1} := by
  let e : (Σ s, {t : T // R s t = L s}) ≃ {p : S × T // R p.1 p.2 = L p.1} :=
    { toFun := fun p => ⟨(p.1,p.2.val),p.2.property⟩
      invFun := fun p => ⟨p.val.1,p.val.2,p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr e,Nat.card_sigma,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => swap_power _ _

theorem fubini_swapped [Fintype T] :
    2^Module.finrank F T * (∑ s, solutions (Module.finrank F W) (R s) (L s)) =
      2^Module.finrank F W * (∑ t, Nat.card {s : S // R s t = L s}) := by
  let e : (Σ t, {s : S // R s t = L s}) ≃ {p : S × T // R p.1 p.2 = L p.1} :=
    { toFun := fun p => ⟨(p.2.val,p.1),p.2.property⟩
      invFun := fun p => ⟨p.val.2,p.val.1,p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [fubini,← Nat.card_congr e,Nat.card_sigma]

#print axioms fubini
#print axioms fubini_swapped

end Gruppen2048.Binary.Fourth.Layer
