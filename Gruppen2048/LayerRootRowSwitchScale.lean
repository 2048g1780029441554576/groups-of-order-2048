module

public import Gruppen2048.LayerRootRowSwitchLink
public import Gruppen2048.LayerSwitchScaled

/-! Exact schedule sizes and reduction to independent extension rows. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space

open Third Third.Wide Switch.Rooms
open scoped Classical

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 1000000

variable {w : ℕ} {s : Family 3 4}

theorem finiteFamily (u : Switch.Mark s) (w : ℕ) : Finite (Switch.Rows.Family (Vec w) (W u)) := by
  have : Finite (Vec w →ₗ[F] W u) := Module.finite_of_finite F
  exact Subtype.finite


theorem schedule_card (hw : w ≤ 2) :
    (schedule w).length = 2^w * Nat.card (First w) := by
  rw [basis_count]
  interval_cases w <;> decide +kernel

noncomputable def raw (u : Switch.Mark s) (P : Switch.Mark.H u)
    (hw : w + Module.finrank F u.val.core = 3) : ℕ :=
  let := Fintype.ofFinite (First w)
  let := finiteFamily u w
  let := Fintype.ofFinite (Switch.Rows.Family (Vec w) (W u))
  ∑ R : First w, ∑ f : Switch.Rows.Family (Vec w) (W u),
    if Switch.Rows.change f R = Switch.Rows.act (quotient u (u.action P) (u.invariant P)) f then
      Tall.counts (u.frame ((lower u hw).symm (Switch.Rows.spanOf f))) P.val else 0

theorem raw_eq (u : Switch.Mark s) (P : Switch.Mark.H u)
    (hw : w + Module.finrank F u.val.core = 3) :
    raw u P hw = Nat.card (First w) * Motion.amount u 3 P.val := by
  let := Fintype.ofFinite (First w)
  let := finiteFamily u w
  let := Fintype.ofFinite (Switch.Rows.Family (Vec w) (W u))
  let := Fintype.ofFinite (Switch.Rows.Space (Vec w) (W u))
  let := Fintype.ofFinite (Switch.Rooms u 3)
  exact (Switch.Mark.fixed_rows u P hw).symm

theorem scale (u : Switch.Mark s) (m : Mark)
    (hr : Module.finrank F u.val.core = m.rank) (hm : 1 ≤ m.rank) (hu : m.rank ≤ 3)
    (hp : ∀ c ∈ m.classes, Orb.mat 3 (decode c.rep) ∈ Motion.group u)
    (ht : ∀ c, ∀ hc : c ∈ m.classes, ∀ hw : m.extra + Module.finrank F u.val.core = 3,
      (c.trials.map (fun t => t.cut.points)).sum =
        2^(m.shearBits+m.extra) * raw u ⟨_,hp c hc⟩ hw) :
    Agrees u m := by
  have hw : m.extra + Module.finrank F u.val.core = 3 := by unfold Mark.extra; omega
  have he : m.extra ≤ 2 := by unfold Mark.extra; omega
  intro c hc
  rw [ht c hc hw,raw_eq,factor,schedule_card he,pow_add]
  simp only [Nat.mul_assoc]

#print axioms schedule_card
#print axioms raw_eq
#print axioms scale

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space
