module

public import Gruppen2048.LayerBases
public import Gruppen2048.LayerOrbSections
public import Gruppen2048.LayerSymbolCompactGate

/-! The two linear components of a shear need only be tested on basis vectors. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Probe

open Third Third.Pairing Sparse Start

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

theorem restUnits {rows : Rows d e} (cr : ∀ x y, cross A.s x y = ev rows x y)
    (p : Params d e h k)
    (ha : ∀ (i : Fin (2^d)) (a : Fin h),
      let x := unpack d i.val
      (p.2.1 (ev rows x x) + (A.S (p.1 x) + A.B x (p.1 x))) a = 0)
    (hb : ∀ (j : Fin e) (a : Fin k), (moved rows r p).2.1 (unit j) a = 0)
    (hc : ∀ (i : Fin d) (j : Fin e) (a : Fin k),
      (moved rows r p).2.2 (unit i) (unit j) a = 0) :
    p ∈ LinearMap.ker (shearMatrix r) := by
  refine in_rest cr p ha ?_ ?_
  · intro j
    have hz (x : Vec e) : (moved rows r p).2.1 x = 0 := by
      rw [← vec_units x,map_sum]
      exact Finset.sum_eq_zero fun u _ => by rw [map_smul,show (moved rows r p).2.1 (unit u) = 0 from funext (hb u),smul_zero]
    rw [hz]
    exact fun _ => rfl
  · intro i j
    have hz (x : Vec d) (y : Vec e) : (moved rows r p).2.2 x y = 0 := by
      rw [← vec_units x,map_sum,LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [map_smul,LinearMap.smul_apply,← vec_units y,map_sum]
      suffices (∑ v : Fin e, (moved rows r p).2.2 (unit u) (y v • unit v)) = 0 by rw [this,smul_zero]
      exact Finset.sum_eq_zero fun v _ => by
        rw [map_smul,show (moved rows r p).2.2 (unit u) (unit v) = 0 from funext (hc u v),smul_zero]
    rw [hz]
    exact fun _ => rfl

#print axioms restUnits
end Gruppen2048.Binary.Fourth.Layer.Probe
