module

public import Gruppen2048.CubicIdCount

/-! Die Identität allein liefert eine Untergrenze für die Summe der
Fixpunktzahlen. Die Ganzzahligkeit der Bahnzahl erlaubt Aufrunden. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Intrinsic

open Gruppen2048.Binary.Third.Interval Pairing
open scoped Classical

variable {d e m n : ℕ}

def idCount (d e m : ℕ) :=
  (2^d - 1) * idValue m e d + (2^d - 1) * (((2^d - 2) * idValue m e (d-1)) / 2)

theorem lineSum_id (he : 0 < e) (h6 : e ≤ 6) (hm : Module.finrank F (Coeffs d) = m)
    (h : e+1 ≤ m) : lineSum he (1 : First d) = idCount d e m := by
  let := Fintype.ofFinite (LineKey (1 : First d))
  unfold lineSum
  refine Eq.trans ?_ (LineKey.sum_identity (d := d) (idValue m e d) (idValue m e (d-1)))
  exact Finset.sum_congr rfl fun a _ => a.id_value he h6 hm h

theorem id_lower_mul (hs : d+e+1 = 11) (hd : 4 ≤ d) (he : 0 < e)
    {ps : Places} (hp : GoodPlaces d m ps) (h : e+1 ≤ m)
    {xs : List (First d × ℕ)} (hx : ClassList xs) :
    idCount d e m ≤ profileCount [d,e,1] * frames d d := by
  classical
  let := bases d
  have hm := (coeffCodec hp).finrank_eq.trans (finrank_vec_frames m)
  have hc : contribution e (1 : First d) ≤ ∑ P : First d, contribution e P :=
    Finset.single_le_sum (f := contribution e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  rw [hx.sum_eq _ (contribution_conj e),← weighted,weighted_eq e hx,contribution_tensor e 1
    (by omega),tensor_split he,lineSum_id he (by omega) hm h] at hc
  rw [DualLabel.profile_intrinsic hs (by omega) he]
  exact (Nat.le_add_right _ _).trans hc

theorem id_lower (hs : d+e+1 = 11) (hd : 4 ≤ d) (he : 0 < e)
    {ps : Places} (hp : GoodPlaces d m ps) (h : e+1 ≤ m)
    {xs : List (First d × ℕ)} (hx : ClassList xs)
    (hb : (n-1) * frames d d < idCount d e m) :
    n ≤ profileCount [d,e,1] := by
  have hm := id_lower_mul hs hd he hp h hx
  by_contra hn
  have hc : profileCount [d,e,1] ≤ n-1 := by omega
  exact Nat.not_lt_of_ge (hm.trans (Nat.mul_le_mul_right _ hc)) hb

theorem lower461 : 88519 ≤ profileCount [4,6,1] :=
  id_lower (by decide) (by decide) (by decide) places_good4 (by decide) reps4 (by decide +kernel)

theorem lower551 : 22110532728 ≤ profileCount [5,5,1] :=
  id_lower (by decide) (by decide) (by decide) places_good5 (by decide) reps5 (by decide +kernel)

theorem lower641 : 5534904045587 ≤ profileCount [6,4,1] :=
  id_lower (by decide) (by decide) (by decide) places_good6 (by decide) reps6 (by decide +kernel)

theorem lower731 : 154952911794 ≤ profileCount [7,3,1] :=
  id_lower (by decide) (by decide) (by decide) places_good7 (by decide) reps7 (by decide +kernel)

theorem lower821 : 56072 ≤ profileCount [8,2,1] :=
  id_lower (by decide) (by decide) (by decide) places_good8 (by decide) reps8 (by decide +kernel)

end Gruppen2048.Binary.Third.Intrinsic
