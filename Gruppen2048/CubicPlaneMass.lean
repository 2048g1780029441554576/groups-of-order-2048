module

public import Gruppen2048.CubicPlaneDouble
public import Gruppen2048.CubicPlaneMixedFixed
public import Gruppen2048.CubicPlaneSix
public import Gruppen2048.CubicPlaneSum
public import Gruppen2048.CubicPlaneCover

/-! Die Gewichtssumme über geordnete Daten ergibt nach der Korrektur
der Vielfachheiten den gesamten höheren Beitrag bei e = 2. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Plane

variable {d : ℕ} {P : First d}

theorem higher_formula (P : First d) [Fintype (Pure P)] [Fintype (Mixed P)] :
    6 * Intrinsic.higherSum 2 P =
      (∑ a : Pure P, mass P 0 a.l a.g) + 3 * (∑ a : Mixed P, mass P 1 a.u.l a.v.l) := by
  classical
  let := Fintype.ofFinite (Intrinsic.TensorKey P 2)
  have he := ordered_sum (P := P) (fun x => x.val.value) Pure.six Mixed.two disjoint_keys cover
  simp only [Pure.value,Mixed.value] at he
  exact he

def pureIndex (a : Pure P) := (a.l,a.g)

def mixedIndex (a : Mixed P) := (a.u.l,a.v.l)

noncomputable def pureCount (P : First d) (l g : Covec d) :=
  Nat.card {a : Pure P // pureIndex a = (l,g)}

noncomputable def mixedCount (P : First d) (l g : Covec d) :=
  Nat.card {a : Mixed P // mixedIndex a = (l,g)}

noncomputable def amount (P : First d) (l g : Covec d) : ℕ :=
  pureCount P l g * mass P 0 l g + 3 * (mixedCount P l g * mass P 1 l g)

theorem higher_pairs (P : First d) [Fintype (Covec d)] :
    6 * Intrinsic.higherSum 2 P = ∑ l : Covec d, ∑ g : Covec d, amount P l g := by
  classical
  let := Fintype.ofFinite (Pure P)
  let := Fintype.ofFinite (Mixed P)
  have hp := sum_key_fibers (pureIndex (P := P)) (fun p => mass P 0 p.1 p.2)
  have hm := sum_key_fibers (mixedIndex (P := P)) (fun p => mass P 1 p.1 p.2)
  rw [higher_formula P]
  refine Eq.trans (congrArg₂ (· + ·) hp (congrArg (3 * ·) hm)) ?_
  rw [Finset.mul_sum,← Finset.sum_add_distrib,Fintype.sum_prod_type]
  rfl

end Gruppen2048.Binary.Third.Plane
