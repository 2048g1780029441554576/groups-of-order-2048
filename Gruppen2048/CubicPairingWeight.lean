module

public import Gruppen2048.CubicPairingMass

/-! Die gemeinsame Zählung über y wird vor der Division durch
die Anzahl der geordneten Basen ausgeführt. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

open Gruppen2048.Binary.Third.Interval

variable {V : Type} [AddCommGroup V] [Module F V] [Module.Finite F V] {k : ℕ}

noncomputable def combined (f : V →ₗ[F] V) (I : Submodule F V) (hi : Stable f I)
    (Y : Submodule F (Module.Dual F V)) (xs : List (First k × ℕ)) : ℕ :=
  (xs.map (fun x => x.2 * monoMoment f I hi Y x.1)).sum

theorem combined_eq (f : V →ₗ[F] V) (I : Submodule F V) (hi : Stable f I)
    (Y : Submodule F (Module.Dual F V)) (h : ∀ y : Y, I ≤ LinearMap.ker y.val)
    (hk : ∀ y : Y, Stable f (LinearMap.ker y.val)) [Fintype Y]
    (xs : List (First k × ℕ)) :
    combined f I hi Y xs =
      ∑ y : Y, monoSum (sectionMap f I (LinearMap.ker y.val) hi (hk y)) xs := by
  induction xs with
  | nil => simp [combined,monoSum]
  | cons x xs ih =>
    unfold combined monoSum at *
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,← Finset.mul_sum,
      sum_monos f I hi Y h hk,ih]

theorem combined_card (f : V →ₗ[F] V) (hf : Function.Injective f)
    (I : Submodule F V) (hi : Stable f I) (Y : Submodule F (Module.Dual F V))
    (h : ∀ y : Y, I ≤ LinearMap.ker y.val)
    (hk : ∀ y : Y, Stable f (LinearMap.ker y.val)) [Fintype Y]
    (e : ℕ) (he : Module.finrank F I ≤ e) {xs : List (First (e - Module.finrank F I) × ℕ)}
    (hx : ClassList xs) :
    (∑ y : Y, Nat.card (Between f I (LinearMap.ker y.val) e)) =
      combined f I hi Y xs / frames (e - Module.finrank F I) (e - Module.finrank F I) := by
  let k := e - Module.finrank F I
  have pos : 0 < frames k k := by
    let := finite_basis k
    rw [← basis_count]
    exact Nat.card_pos
  have hw : combined f I hi Y xs =
      (∑ y : Y, Nat.card (Between f I (LinearMap.ker y.val) e)) * frames k k := by
    rw [combined_eq f I hi Y h hk,Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [section_card f I _ hi (hk y) (h y) e he]
    exact based_weighted _ (section_inj f hf I _ hi (hk y)) hx
  rw [hw,Nat.mul_div_cancel _ pos]

end Gruppen2048.Binary.Third.Pairing
