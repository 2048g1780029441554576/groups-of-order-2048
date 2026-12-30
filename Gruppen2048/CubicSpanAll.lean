module

public import Gruppen2048.CubicSpanVanish
public import Gruppen2048.CubicSpanLift
public import Gruppen2048.CubicSpanRestrict
public import Gruppen2048.CubicPlaneCover

/-! Für jeden Rang folgen alle Bedingungen des Zeilenraums bereits
aus dem Träger. Die zulässigen Funktionale hängen deshalb nur vom
Träger und von der Matrix ab. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

variable {d : ℕ}

theorem rows_le_support (t : TensorFn d) (ht : tensorLaw t) (hq : tensorIn t ⊤) :
    tensorRows t ≤ supportRows t := by
  intro a ha
  obtain ⟨U,hu⟩ := (mem_tensorRows t a).mp ha
  have hh (x : Vec d) (hx : ∀ p ∈ tensorSpan t, p.1 x = p.2) : diag a x = 0 := by
    rw [hu,span_tensor_zero t ht x hx,map_zero]
  have hk (x y : Vec d) (hx : ∀ p ∈ tensorSpan t, p.1 x = 0)
      (hy : ∀ p ∈ tensorSpan t, p.1 y = 0) : bil a x y + bil a y x = 0 := by
    rw [← pol_diag,pol,hu,hu,hu,← map_sub,← map_sub,
      show t (x+y) - t x - t y = 0 from span_polar_zero t ht hq x y hx hy,map_zero]
  obtain ⟨T,hT,he⟩ := span_restriction (tensorSpan t) a hh hk
  exact span_lift t T hT a he

theorem restrictions_span (P : First d) (t : TensorFn d) (ht : tensorLaw t) (hq : tensorIn t ⊤) :
    restrictions P t = Plane.planeRestrictions P (tensorSpan t) := by
  rw [restrictions,sup_comm (tensorRows t),sup_assoc,sup_eq_right.mpr (rows_le_support t ht hq)]
  rfl

theorem allowed_span (P : First d) (t : TensorFn d) (ht : tensorLaw t) (hq : tensorIn t ⊤) :
    allowed P t = (Plane.planeRestrictions P (tensorSpan t)).dualAnnihilator := by
  rw [allowed_eq,restrictions_span P t ht hq]

end Gruppen2048.Binary.Third.Pairing
