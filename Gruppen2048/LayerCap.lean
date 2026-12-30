module

public import Gruppen2048.LayerMove

/-! Die beiden mittleren Invarianten des gespeicherten Systems.
Für innere Kommutatoren liest man direkt die gegebene Kopplung D. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Start

open Third Third.Layers Third.Layers.Model

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k} (o : Start r)

noncomputable def cap (x : Lower r) :=
  vary r o.t x.val.1 (bottom r x)

theorem piece_zero (x : Lower r) : piece r (x,0) = bottom r x := by
  funext u v
  change topAdd (bottom r x) 0 u v = _
  simp [topAdd,bil]

theorem cap_law (x : Lower r) : System r (o.g+x.val.1) (o.cap x) := by
  have he := (vary_iff o.law _ _).mpr (piece_law (x,0))
  rw [piece_zero] at he
  exact he

theorem cap_eq (x : Lower r) : o.cocycle (x,0) =
    (parent A (o.g+x.val.1)).pack (first A.s) r.T r.C (o.cap x) := by
  rw [cocycle,piece_zero]
  rfl

theorem cap_right (x : Lower r) (y : Twist A.s) (v : Vec e) :
    o.cap x y (firstFactor A.s v) = o.t y (firstFactor A.s v) +
      carrierInc r.T (bottom r x y (firstFactor A.s v)) := by
  have hz : (firstFactor A.s v).2 = 0 := rfl
  simp [cap,vary,hz,liftG,sectionLift,bitLift_zero]

theorem cap_left (x : Lower r) (y : Twist A.s) (v : Vec e) :
    o.cap x (firstFactor A.s v) y = o.t (firstFactor A.s v) y +
      carrierInc r.T (bottom r x (firstFactor A.s v) y) := by
  have hz : (firstFactor A.s v).2 = 0 := rfl
  simp [cap,vary,hz,liftG,sectionLift,bitLift_zero]

theorem cap_square (x : Lower r) (v : Vec e) :
    o.cap x (firstFactor A.s v) (firstFactor A.s v) =
      o.t (firstFactor A.s v) (firstFactor A.s v) + carrierInc r.T (x.val.2.1 v) := by
  rw [o.cap_right]
  exact congrArg (fun z => _ + carrierInc r.T z) ((bottom_input x).sq v)

theorem cap_skew (x : Lower r) (y : Twist A.s) (v : Vec e) :
    o.cap x y (firstFactor A.s v) - o.cap x (firstFactor A.s v) y =
      (o.t y (firstFactor A.s v) - o.t (firstFactor A.s v) y) +
      carrierInc r.T (x.val.2.2 y.2 v) := by
  rw [o.cap_right,o.cap_left,add_sub_add_comm,← map_sub]
  exact congrArg (fun z => _ + carrierInc r.T z) ((bottom_input x).skew y v)

theorem inside (x : Lower r) (u v : Vec e) :
    o.cap x (firstFactor A.s u) (firstFactor A.s v) -
    o.cap x (firstFactor A.s v) (firstFactor A.s u) = carrierInc r.T (r.D u v) := by
  let g := o.g + x.val.1
  let D := parent A g
  let m (w : Vec e) := carrierPair A.S w 0
  let kelt (w) := kernelElt (A.law g) (m w)
  have he (v w) := (o.cap_law x).core_pack (kelt v) (kelt w)
  have hc : kelt u * kelt v = kelt v * kelt u :=
    (kernel_commute (A.law g) (m u) (m v)).eq
  let p := (o.raw (x,0)).val
  have hr : read p = r := (make_factor (o.valid (x,0))).choose_spec.1
  have hb : (o.cocycle (x,0) (kelt u) (kelt v) - o.cocycle (x,0) (kelt v) (kelt u)) =
      r.D u v := by
    rw [← o.raw_eq (x,0)]
    have hi := (read_spec p).2.2 (m u) (m v)
    rw [hr] at hi
    exact hi.symm
  rw [o.cap_eq] at hb
  have h1 := he u v
  have h2 := he v u
  change D.core _ _ _ _ _ _ _ = o.cap x (firstFactor A.s u) (firstFactor A.s v) at h1
  change D.core _ _ _ _ _ _ _ = o.cap x (firstFactor A.s v) (firstFactor A.s u) at h2
  rw [← h1,← h2,← hb,map_sub,Chart.core,Chart.core,hc]
  have hz (v) : D.z (kelt v) = 0 := rfl
  simp only [hz,map_zero,sub_zero]
  abel

#print axioms inside

end Gruppen2048.Binary.Fourth.Layer.Start
