module

public import Gruppen2048.CubicPlaneWay
public import Gruppen2048.CubicPlanePureMotion
public import Gruppen2048.CubicPlaneMixedMotion

/-! Die Summe einer Zeile bleibt beim Basiswechsel aus dem
Zentralisator erhalten. Die zweite Linearform wird dabei umnummeriert. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Plane

open Pairing Pairing.Route

variable {d m : ℕ} {P Q : First d} {ps : Places} {xs gs : List ℕ}
    {moves : List Move} {tab : List Seed} {rs : List Step}

theorem amount_move (h : P * Q = Q * P) (l g : Covec d) :
    amount P l g = amount P (pullForm Q l) (pullForm Q g) := by
  rw [amount,amount,pure_amount_move h,mixed_amount_move h]

def reindex (Q : First d) : Covec d ≃ Covec d where
  toFun := pullForm Q
  invFun := pullForm Q⁻¹
  left_inv := pureMove_pull_inv_left Q
  right_inv := pureMove_pull_inv_right Q

theorem fastRow_move (hp : GoodPlaces d m ps) (hg : DualColumns P gs)
    (h : P * Q = Q * P) (l : Covec d) :
    fastRow d m ps gs (covecCode l) = fastRow d m ps gs (covecCode (pullForm Q l)) := by
  let := Fintype.ofEquiv _ (covecEquiv d).symm
  rw [fastRow_eq hp hg,fastRow_eq hp hg,row,row,codeSum,codeSum]
  refine Fintype.sum_equiv (reindex Q) _ _ ?_
  intro g
  rw [entry_eq hp hg,entry_eq hp hg]
  exact amount_move h l g

theorem certify_rows (hp : GoodPlaces d m ps) (hx : GoodMatrix d xs)
    (hg : dualCheck d xs gs = true) (hm : moves.all (goodMove d xs) = true)
    (ht : tabOK d m ps gs tab) (hr : rs.all (goodStep moves tab) = true)
    (he : rs.map Prod.fst = List.range (2^d)) {n : ℕ} (hn : tally rs = n) :
    sparse d m ps gs = n := by
  have hh := decode_encodes hx
  exact (fastRow_sum hh hm ht hr he
    (fun _ h => fastRow_move hp (dualCheck_ok hh hg) h)).trans hn

end Gruppen2048.Binary.Third.Plane
