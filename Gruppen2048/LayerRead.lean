module

public import Gruppen2048.LayerCap

/-! Quadrate und Kommutatoren des Fehlerterms im gemeinsamen
Elterntransport. Alle Formeln gelten für beliebiges k. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Layers

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

theorem mixed_add {g : Pair d → Vec h} {t : Twist A.s → Twist A.s → Third.Carrier r.T}
    (ht : System r g t) (u : Vec e) (x : Twist A.s) (v : Vec e) :
    t (firstFactor A.s u * x) (firstFactor A.s v) -
      t (firstFactor A.s v) (firstFactor A.s u * x) =
    (t (firstFactor A.s u) (firstFactor A.s v) - t (firstFactor A.s v) (firstFactor A.s u)) +
      (t x (firstFactor A.s v) - t (firstFactor A.s v) x) := by
  let j := (middle A.s).j
  have he (w) (y z : Twist A.s) :
      t (j w) y + t (j w * y) z - t (j w) (y*z) - t y z = 0 := by
    have hh := ht.law (j w) y z
    have hz : first A.s (j w) = 0 := rfl
    simp only [hz,map_zero,LinearMap.zero_apply,Pi.zero_apply,zero_add] at hh
    exact hh
  have h1 := he u x (j v)
  have h2 := he v (j u) x
  have h3 := he u (j v) x
  have hc (w) (y : Twist A.s) : j w * y = y * j w := (middle A.s).comm w y
  rw [hc v x] at h3
  rw [hc v (j u)] at h2
  change t (j u * x) (j v) - t (j v) (j u * x) = (t (j u) (j v) - t (j v) (j u)) +
    (t x (j v) - t (j v) x)
  rw [sub_eq_zero,sub_eq_iff_eq_add] at h1 h2 h3
  rw [eq_sub_of_add_eq' h1,eq_sub_of_add_eq h2,eq_sub_of_add_eq h3]
  abel

namespace Start

variable (o : Start r) (x y : Lower r) (a : Vec d →ₗ[F] Vec e)
    (b : Vec e →ₗ[F] Vec h) {w : Twist A.s → Vec h}
    (hw : ∀ v, w (firstFactor A.s v) = b v)
    {c : Twist A.s → Twist A.s → Vec k}
    (hc : ∀ u v, carrierInc r.T (c u v) =
      Above.residue r.T (first A.s) r.C (o.cap x) (o.cap y) (midMove A.s a) w u v)

include hc hw in
theorem read_sq (h0 : w 1 = 0) (v : Vec e) :
    c (firstFactor A.s v) (firstFactor A.s v) =
      x.val.2.1 v - y.val.2.1 v - r.T (b v) := by
  let z := firstFactor A.s v
  have he : z*z = 1 := by
    change (middle A.s).j v * (middle A.s).j v = _
    rw [← (middle A.s).add,twice,(middle A.s).zero]
  have hz : first A.s (firstFactor A.s v) = 0 := rfl
  have hd : Above.liftW r.T w z + Above.liftW r.T w z = carrierInc r.T (r.T (b v)) := by
    rw [Above.liftW,show w z = b v from hw _]
    exact ((standardLayers r.T).dbl (carrierPair r.T (b v) 0)).symm
  apply carrierInc_injective r.T
  rw [hc,Above.residue,midMove_fst,o.cap_square,o.cap_square,hz,map_zero,LinearMap.zero_apply,
    map_zero,sub_zero,map_sub,map_sub]
  have hl : Above.liftW r.T w 1 = 0 := by rw [Above.liftW,h0]; rfl
  rw [he,hl,← hd]
  abel

include hc hw in
theorem read_skew (u : Twist A.s) (v : Vec e) :
    c u (firstFactor A.s v) - c (firstFactor A.s v) u =
      x.val.2.2 u.2 v - y.val.2.2 u.2 v - r.D (a u.2) v - r.C u.2 (b v) := by
  let z := firstFactor A.s v
  have hz : first A.s z = 0 := rfl
  have he : z*u = u*z := (middle A.s).comm v u
  have hu : o.cap y (midMove A.s a u) z - o.cap y z (midMove A.s a u) =
      carrierInc r.T (r.D (a u.2) v) + (o.cap y u z - o.cap y z u) := by
    rw [midMove_apply,mixed_add (o.cap_law y),o.inside]
  apply carrierInc_injective r.T
  rw [map_sub,hc,hc,Above.residue,Above.residue,midMove_fst,hw]
  rw [hz,he,map_zero,LinearMap.zero_apply,map_zero,sub_zero]
  have ht := o.cap_skew x u v
  have hv := o.cap_skew y u v
  rw [sub_eq_iff_eq_add.mp hu,sub_eq_iff_eq_add.mp hv,sub_eq_iff_eq_add.mp ht]
  simp only [first,map_sub]
  abel

end Start
end Gruppen2048.Binary.Fourth.Layer
