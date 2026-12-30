module

public import Gruppen2048.LayerRootRowNarrowTest

/-! On the central subgroup the projected discrepancy of a rest shear
vanishes, so the projected gauge is determined on basis elements. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Fast

open Third Third.Pairing Third.Support Start Probe

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}
    {n : ℕ} {M : Mat} {B : Bank n} {seed : Seed r}
    {v : Vec n → Sheet r} {g : Layout d} {b : Shift}

theorem projectedGauge {c : Change r} {f : Gauge r} {q : Pair d → Vec k}
    {a : Vec d →ₗ[F] Vec e} {p : Vec e →ₗ[F] Vec h} (s : Seed r)
    (hj : c.j = midMove A.s a) (hz : c.Z = 1)
    (hr : c.Rel (bump r s.t q) s.t f)
    (hu : ∀ i, carrierProj r.T (f (firstFactor A.s (unit i))) = p (unit i)) :
    ∀ x, carrierProj r.T (f (firstFactor A.s x)) = p x := by
  let w := fun x => carrierProj r.T (f (firstFactor A.s x))
  have ha (x y) : w (x+y) = w x + w y := by
    have hh := congrArg (carrierProj r.T) (hr (firstFactor A.s x) (firstFactor A.s y))
    have hxy : firstFactor A.s (x+y) = firstFactor A.s x * firstFactor A.s y := (middle A.s).add x y
    rw [← hxy,map_add,map_add,c.killed,add_zero,map_sub,c.proj,hj,hz,
        midMove_fst,midMove_fst] at hh
    have hproj (z) : carrierProj r.T (carrierInc r.T z) = 0 := (standardLayers r.T).proj_inc z
    have hid (z) : (1 : First h) z = z := rfl
    simp only [hid,bump,map_add,hproj,add_zero,sub_self] at hh
    exact hh
  refine fromVectorUnits (fun x => w x = p x) ?_ ?_ hu
  · have hh := ha 0 0
    rw [zero_add] at hh
    rw [map_zero]
    exact (add_left_cancel ((add_zero (w 0)).trans hh)).symm
  · intro x y hx hy
    rw [ha,hx,hy,map_add]

theorem restBasisAt (hg : B.Good seed v)
    (hf : Fits M (1 : First d) (1 : First e) (1 : First h) (MulEquiv.refl (V k)))
    (he : B.narrowChecks g M e h b = true) (u : Params d e h k)
    (ha : ∀ i j, u.1 (unit i) j = unpack e b.a[i.val]! j)
    (hb : ∀ (i : Fin e) j, unpack h (b.lW e (2^i.val)).1 j = u.2.1 (unit i) j) :
    seed.start.Offset 0 u.1 u.2.1 (upper k g b.q) := by
  simp only [Bank.narrowChecks,Bool.and_eq_true] at he
  have hx (i) : midMove A.s u.1 (genH A.s i) =
      (unpack e b.a[i.val]!, (1 : First d) (unit i)) := by
    change ((0 : Vec e) + u.1 (unit i),unit i) = _
    rw [zero_add,funext (ha i)]
    rfl
  obtain ⟨c,hm,_,hz,hu,hj⟩ := Shift.realize hg.deck hf he.1 (j:=midMove A.s u.1)
    (fun _ => rfl) (midMove_fst _ _) hx (fun _ _ => rfl)
  obtain ⟨f,hw,hr⟩ := Shift.passedNarrow g hg.deck hm hg.base hg.base seed.legal seed.legal he.2
  refine seed.origin hj hz hu (projectedGauge seed hj hz hr ?_) hr
  intro i
  rw [hw,← pow_unit i,b.wmap,pow_unit]
  exact funext (hb i)

#print axioms projectedGauge
#print axioms restBasisAt
end Gruppen2048.Binary.Fourth.Layer.Fast
