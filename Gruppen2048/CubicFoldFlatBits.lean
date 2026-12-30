module

public import Gruppen2048.CubicFoldFlatMass
public import Gruppen2048.CubicFoldDesk

/-! Die Lage relativ zur letzten Koordinate lässt sich direkt aus der
Basis und der Bitmaske des Unterraums ablesen. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold.Flat

variable {d e r : ℕ}

def low (d : ℕ) (xs : List ℕ) := xs.all fun x => !(x.testBit d)
def scalarIn (d : ℕ) (xs : List ℕ) := (spanMask d xs).testBit (2^d)

theorem low_iff (d : ℕ) (xs : List ℕ) : low d xs = true ↔ flat (carrier d xs) := by
  have hh (p : Target d) (x : ℕ) (h : targetCodec d p = unpack (d+1) x) :
      (!x.testBit d) = true ↔ p.2 = 0 := by
    have hu := (targetMap_hi p).symm.trans (congrFun h (Fin.last d))
    rw [hu]
    cases hx : x.testBit d <;> simp [unpack,hx]
  rw [low,List.all_eq_true]
  constructor
  · intro h
    have hl : carrier d xs ≤ LinearMap.ker (LinearMap.snd F (Covec d) F) := by
      refine Submodule.span_le.mpr ?_
      rintro p ⟨x,hx,hp⟩
      exact (hh p x hp).mp (h x hx)
    exact fun p hp => hl hp
  · intro h x hx
    let p := (targetCodec d).symm (unpack (d+1) x)
    have hu : targetCodec d p = unpack (d+1) x := LinearEquiv.apply_symm_apply _ _
    exact (hh p x hu).mpr (h p (Submodule.subset_span ⟨x,hx,hu⟩))

theorem scalar_word (d : ℕ) :
    (targetCodec d).symm (unpack (d+1) (2^d)) = (0,1) := by
  apply (targetCodec d).injective
  rw [LinearEquiv.apply_symm_apply,show unpack (d+1) (2^d) = unit (Fin.last d) from
    deltaWords_unpack_pow (Fin.last d)]
  change unit (Fin.last d) = targetMap d (0,1)
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [targetMap_hi]
    simp [unit]
  · rw [targetMap_lo]
    simp [unit,Ne.symm (Fin.castSucc_ne_last j)]

theorem scalarIn_iff (d : ℕ) (xs : List ℕ) :
    scalarIn d xs = true ↔ splitOff (carrier d xs) := by
  have h : 2^d < 2^(d+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [scalarIn,spanMask_testBit,scalar_word,and_iff_right h]
  rfl

theorem decode_axes (h : GoodMatrix d (axes d)) : decode d (axes d) = 1 := by
  have hg := decode_encodes h
  apply LinearEquiv.ext
  intro v
  rw [array_unit_sum v,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,hg.2.2 i,axes_get i,deltaWords_unpack_pow]
  rfl

theorem apply_rep {u : Desk.Item} {L : Submodule F (Target d)}
    (he : e ≤ 6) (hr : Module.finrank F L = r+1) (hle : r+1 ≤ e)
    (hu : Desk.Valid (1 : First d) e u)
    (hd : boundedRank (d+1) u.1 = r+1)
    (hf : low d u.1 = true ↔ flat L) (hs : scalarIn d u.1 = true ↔ splitOff L) :
    highPart (1 : First d) e L = u.2 := by
  have hk := (carrier_rank d u.1).symm.trans hd
  exact (fixed_value he (by omega) (hr.le.trans hle) (hr.trans hk.symm)
    (hf.symm.trans (low_iff d u.1)) (hs.symm.trans (scalarIn_iff d u.1))).trans hu.2.symm

end Gruppen2048.Binary.Third.Pairing.Fold.Flat
