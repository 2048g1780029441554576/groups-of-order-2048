module

public import Gruppen2048.CubicFoldInside
public import Gruppen2048.CubicFoldLayerSize
public import Gruppen2048.CubicFoldList
public import Gruppen2048.CubicFoldTest

/-! Jeder Tabelleneintrag enthält nur den Zuwachs an der Zielstelle.
Die Differenz darf bereits vor der Abtrennung der echten Träger
gebildet werden, da jede beteiligte Funktion monoton ist. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

open Gruppen2048.Binary.Third.Interval

variable {d m k : ℕ} {P : First d} {L K : Submodule F (Target d)}
  {ps : Places} {ts : List Test} {us gs xs : List ℕ}

noncomputable def gain (P : First d) (L K : Submodule F (Target d)) (k : ℕ) :=
  exactSpan P L K k - (if k = 0 then 0 else exactSpan P L K (k-1))

def gainBelow (d m k : ℕ) (ps : Places) (ts : List Test) (gs us xs : List ℕ) :=
  countBelow d m k ps ts gs us xs -
    (if k = 0 then 0 else countBelow d m (k-1) ps ts gs us xs)

theorem gain_add (hs : Stable (pullPair P) L) (h : L ≤ K)
    (hk : k ≤ 5) [Fintype (StrictUnder P L)] :
    (∑ J : StrictUnder P L, gain P J.val K k) + gain P L K k =
      below P L K k - (if k = 0 then 0 else below P L K (k-1)) := by
  cases k with
  | zero =>
    simpa only [gain,ite_true,Nat.sub_zero] using strict_add_exactSpan P L K hs 0
  | succ k =>
    have h1 := sum_sub_add
      (fun J : StrictUnder P L => exactSpan P J.val K (k+1))
      (fun J : StrictUnder P L => exactSpan P J.val K k)
      (fun J => exactSpan_mono P J.val K (J.property.1.le.trans h) k hk)
    have h2 := strict_add_exactSpan P L K hs k
    have h3 := strict_add_exactSpan P L K hs (k+1)
    have h4 := exactSpan_mono P L K h k hk
    simp only [gain,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one]
    omega

theorem gainBelow_eq (hp : GoodPlaces d m ps) (ht : Covers d ts) (hg : DualColumns P gs)
    (hr : boundedRank (d+1) us = us.length)
    (hl : Stable (pullPair P) (carrier d us))
    (hs : boundedRank (d+1) (us ++ xs) = boundedRank (d+1) xs)
    (hk : k ≤ 5) [Fintype (StrictUnder P (carrier d us))] :
    gainBelow d m k ps ts gs us xs =
      (∑ J : StrictUnder P (carrier d us), gain P J.val (carrier d xs) k) +
        gain P (carrier d us) (carrier d xs) k := by
  rw [gain_add hl ((carrier_le_iff d us xs).2 hs) hk,gainBelow,
    countBelow_eq hp ht hg us xs hr hs hk,
    countBelow_eq hp ht hg us xs hr hs (show k-1 ≤ 5 by omega)]

end Gruppen2048.Binary.Third.Pairing.Fold
