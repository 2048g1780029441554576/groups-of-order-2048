module

public import Gruppen2048.CubicAllWeight

/-! Die Differenzformel gilt für alle Tensoren mit positiver Lücke,
unabhängig von der Dimension ihres Trägers. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

open Gruppen2048.Binary.Third.Interval Pairing

namespace Intrinsic.TensorKey

variable {d e : ℕ} {P : First d} (u : TensorKey P e)

noncomputable def cumulative (k : ℕ) :=
  total (changeCoeffs P 1) (tensorRows u.t) (u.pair 0).lower u.Y k

theorem difference (he : e ≤ 6) {k : ℕ} (hg : u.gap = k+1) :
    u.value = u.cumulative (k+1) - u.cumulative k := by
  let := Fintype.ofFinite u.Y
  have hn : k+1 ≤ 5 := by have := u.gap_lt; omega
  unfold cumulative
  refine (u.value_eq he).symm.trans (Eq.trans ?_ (total_diff (changeCoeffs P 1)
    (changeColumnsEquiv P 1).injective (tensorRows u.t) (u.pair 0).lower u.Y
    (fun y => (u.pair y).le) (fun y => (u.pair y).upper) k hn).symm)
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [(u.pair y).space_count,show (u.pair y).gap = k+1 from hg]
  rfl

theorem value_cumulative (he : e ≤ 6) :
    u.value = u.cumulative u.gap - (if u.gap = 0 then 0 else u.cumulative (u.gap - 1)) := by
  cases h : u.gap with
  | zero => simp [value,h,cumulative,total]
  | succ k => simpa only [Nat.succ_ne_zero,ite_false,Nat.succ_sub_one] using u.difference he h

end Intrinsic.TensorKey

theorem LineKey.value_diff {d k : ℕ} {P : First d} (a : LineKey P) (hk : k ≤ 4) :
    let u := a.asKey (e := k+2) (by omega)
    u.value = u.cumulative (k+1) - u.cumulative k := by
  dsimp only
  apply Intrinsic.TensorKey.difference _ (by omega)
  change k+2 - Module.finrank F (tensorRows a.tensor) = k+1
  rw [a.rank]
  omega

namespace Pairing

variable {V : Type} [AddCommGroup V] [Module F V] [Module.Finite F V] {k : ℕ}

theorem weight_bot_rank (f : V →ₗ[F] V) (I N : Submodule F V) (hi : Stable f I)
    (h : I ≤ N) (A : First k) :
    weight f I hi N.dualAnnihilator A ⊥ =
      (∑ x : Vec k, 2^((k+1) * Module.finrank F V -
        Module.finrank F (rawSpace f I N A (0 : Vec 0 →ₗ[F] Vec k) x))) / 2^k := by
  simpa only [LinearMap.range_zero,zero_mul,add_zero] using
    weight_rank f I N hi h A (0 : Vec 0 →ₗ[F] Vec k)

end Pairing

end Gruppen2048.Binary.Third
