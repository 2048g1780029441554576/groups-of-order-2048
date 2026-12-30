module

public import Gruppen2048.CubicFoldEval
public import Gruppen2048.CubicFoldLayers
public import Gruppen2048.CubicFoldMonotone
public import Gruppen2048.CubicFoldSupports

/-! Die Fixpunktformel nach Trägern. In jedem Summanden werden zuerst
alle zulässigen Tensoren gemeinsam berücksichtigt. Die echte Bilddimension
wird anschließend durch zwei endliche Differenzen erzwungen. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

open Gruppen2048.Binary.Third.Interval

variable {d e : ℕ} (P : First d) (L : Supports P e)

theorem key_price (t : Layer P L.val) (k : ℕ) :
    (key P L t).cumulative k = price P L.val L.val k t.val := by
  have he : (key P L t).Y = (Plane.planeRestrictions P L.val).dualAnnihilator := by
    rw [Intrinsic.TensorKey.Y,allowed_span P _ (key P L t).law (key P L t).quad,key_span]
  rw [Intrinsic.TensorKey.cumulative,he]
  rfl

theorem layer_count (he : e ≤ 6) :
    (let := Fintype.ofFinite (Layer P L.val)
     ∑ t : Layer P L.val, (key P L t).value) = pieceCount P L.val e := by
  let := Fintype.ofFinite (Layer P L.val)
  dsimp only [pieceCount]
  simp only [fun t : Layer P L.val => (key P L t).value_cumulative he,key_gap,key_price]
  cases h : e - Module.finrank F L.val with
  | zero =>
    simp only [ite_true,Nat.sub_zero]
    rfl
  | succ k =>
    have : Finite (Target d) := target_finite d
    have hp : Module.finrank F L.val ≠ 0 := fun hh => L.property.1 (Submodule.finrank_eq_zero.mp hh)
    simp only [Nat.succ_ne_zero,ite_false,Nat.succ_sub_one]
    exact price_diff P L.val L.val le_rfl k (by omega)

noncomputable def count (e : ℕ) : ℕ :=
  let := Fintype.ofFinite (Supports P e)
  ∑ L : Supports P e, pieceCount P L.val e

theorem count_eq (he : e ≤ 6) : Intrinsic.tensorSum e P = count P e := by
  let := Fintype.ofFinite (Supports P e)
  rw [tensorSum_eq]
  exact Finset.sum_congr rfl fun L _ => layer_count P L he

noncomputable def formula (e : ℕ) (xs : List (First d × ℕ)) : ℕ :=
  (xs.map (fun x => x.2 * count x.1 e)).sum / frames d d

theorem profile (hs : d+e+1 = 11) (hd : 4 ≤ d) (he : 0 < e)
    {xs : List (First d × ℕ)} (hx : ClassList xs) :
    profileCount [d,e,1] = formula e xs := by
  rw [Intrinsic.profile_tensor hs hd he hx]
  unfold Intrinsic.tensorFormula formula
  simp only [fun P : First d => count_eq (e := e) P (by omega)]

theorem profile731 :
    profileCount [7,3,1] = formula 3 (representatives 7 matrices7 weights7) :=
  profile (by decide) (by decide) (by decide) reps7

end Gruppen2048.Binary.Third.Pairing.Fold
