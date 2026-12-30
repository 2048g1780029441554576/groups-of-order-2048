module

public import Gruppen2048.CubicRouteWalk
public import Gruppen2048.CubicRouteCost
public import Gruppen2048.CubicRouteMotion
public import Gruppen2048.CubicRouteMass
public import Gruppen2048.CubicIdLower

/-! Die Zeilenliste muss dieselben Quellen in derselben Reihenfolge
wie die vollständige Aufzählung aller zulässigen Paare haben.
Für jede Zeile wird ihr Weg zu einem geprüften Tabellenwert kontrolliert. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Route

variable {d m k : ℕ} {P : First d} {xs gs : List ℕ} {ps : Places}
    {moves : List Move} {tab : List Entry} {rs : List Row}

theorem sum_routes (hp : GoodPlaces d m ps) (hx : Encodes P xs)
    (hg : DualColumns P gs) (hk : k ≤ 4) (hm : moves.all (goodMove d xs) = true)
    (ht : validTab d m k ps gs tab) (hr : parts d gs moves tab rs = true)
    (he : rs.map Prod.fst = linePairs d gs) :
    Intrinsic.lineSum (e := k+2) (by omega) P = cost rs := by
  rw [lineSum_pairs hp hg hk,← he]
  refine parts_cost ht hr ?_
  intro js p q hu hv hc
  refine cell_of_motion hp hg hk hu hv hc (walk_ok hx hm ?_)
  unfold connects at hc
  rw [Bool.and_eq_true, Bool.and_eq_true] at hc
  exact hc.1.1

theorem certify (hp : GoodPlaces d m ps) (hx : GoodMatrix d xs)
    (hg : dualCheck d xs gs = true) (hk : k ≤ 4) (hm : moves.all (goodMove d xs) = true)
    (ht : validTab d m k ps gs tab) (hr : parts d gs moves tab rs = true)
    (he : rs.map Prod.fst = linePairs d gs) {n : ℕ} (hn : cost rs = n) :
    Intrinsic.lineSum (e := k+2) (by omega) (decode d xs) = n :=
  (sum_routes hp (decode_encodes hx) (dualCheck_ok (decode_encodes hx) hg) hk hm ht hr he).trans hn

theorem start_value {e : ℕ} (he : 0 < e) (h6 : e ≤ 6) (hp : GoodPlaces d m ps) (h : e+1 ≤ m)
    (hx : GoodMatrix d xs) (ho : ∀ i : Fin d, xs[i.val]! = 2^i.val) :
    Intrinsic.lineSum he (decode d xs) = Intrinsic.idCount d e m := by
  have heq : decode d xs = 1 := by
    refine LinearEquiv.ext fun x => ?_
    have hu (i : Fin d) : decode d xs (unit i) = unit i := by
      rw [(decode_encodes hx).2.2 i,ho i,unpack_pow]
    change decode d xs x = x
    conv_lhs => rw [← vec_units x,map_sum]
    simp only [map_smul,hu,vec_units]
  rw [heq]
  exact Intrinsic.lineSum_id he h6
    ((coeffCodec hp).finrank_eq.trans (Interval.finrank_vec_frames m)) h

end Gruppen2048.Binary.Third.Pairing.Route
