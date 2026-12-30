module

public import Gruppen2048.QuarticFlatIncDouble

/-! The three plane types and exact denominators in their counts. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Incidence

open Third Third.Pairing

variable {V : Type} [AddCommGroup V] [Module F V] [Finite V]
    {D : V →ₗ[F] V} {x y : V}

noncomputable def nulls {W : Type} [AddCommGroup W] [Module F W] (T : V →ₗ[F] W) :=
  Nat.card (LinearMap.ker T)

theorem nulls_eq {W : Type} [AddCommGroup W] [Module F W] (T : V →ₗ[F] W) :
    nulls T = 2 ^ (Module.finrank F V - Module.finrank F (LinearMap.range T)) := by
  rw [nulls,Module.natCard_eq_pow_finrank (K := F),Nat.card_zmod,
    ← T.finrank_range_add_finrank_ker,Nat.add_sub_cancel_left]

theorem root_count (D : V →ₗ[F] V) :
    (Nat.card (root D)-1) * nulls D = nulls (square D) - nulls D := by
  have he : nulls (square D) = Nat.card (root D) * nulls D := by
    rw [nulls_eq D]
    exact preimage_rank D (LinearMap.ker D)
  rw [he,Nat.sub_mul,one_mul]

theorem nulls_le (D : V →ₗ[F] V) : nulls D ≤ nulls (square D) := by
  have hl : LinearMap.ker D ≤ LinearMap.ker (square D) := by
    intro x h
    change D (D x) = 0
    rw [LinearMap.mem_ker.mp h,map_zero]
  exact Nat.card_le_card_of_injective (Submodule.inclusion hl) (Submodule.inclusion_injective hl)

noncomputable def planeSum (D : V →ₗ[F] V) (w : ℕ → ℕ) :=
  tally fun J : Plane D => w (degree J)

theorem marked_top (D : V →ₗ[F] V) (w : ℕ → ℕ) :
    marked D w ⊤ = 3 * planeSum D w := by
  unfold marked planeSum
  simp only [meetSize,top_inf_eq,plane_card,show 4-1 = (3 : ℕ) from rfl,mul_tally]

theorem six_sum (r : Regular D) (w : ℕ → ℕ) :
    planeSum D w * 6 = (nulls D-1)*(nulls D-2)*w 4 +
      (nulls (square D)-nulls D)*w 2*3 + (nulls (cycle D)-1)*w 1*2 := by
  have h := double_count r w ⊤
  rw [marked_top] at h
  simp only [meetSize,top_inf_eq,← nulls.eq_def,← mul_assoc,root_count] at h
  have he : nulls (square D)-1 = (nulls (square D)-nulls D) + (nulls D-1) := by
    have := nulls_le D
    have hp : 0 < nulls D := Nat.card_pos
    omega
  rw [he,add_mul,add_mul] at h
  ring_nf at h ⊢
  omega

noncomputable def trivialCount (D : V →ₗ[F] V) := (nulls D-1)*(nulls D-2)/6
noncomputable def skewCount (D : V →ₗ[F] V) := (nulls (square D)-nulls D)/2
noncomputable def cycleCount (D : V →ₗ[F] V) := (nulls (cycle D)-1)/3

theorem plane_sum (r : Regular D) (w : ℕ → ℕ) :
    planeSum D w = trivialCount D * w 4 + skewCount D * w 2 + cycleCount D * w 1 := by
  have h4 := six_sum r (fun i => if i = 4 then 1 else 0)
  have h2 := six_sum r (fun i => if i = 2 then 1 else 0)
  have h1 := six_sum r (fun i => if i = 1 then 1 else 0)
  simp at h4 h2 h1
  have e4 : (nulls D-1)*(nulls D-2) = trivialCount D * 6 := by unfold trivialCount; omega
  have e2 : nulls (square D)-nulls D = skewCount D * 2 := by unfold skewCount; omega
  have e1 : nulls (cycle D)-1 = cycleCount D * 3 := by unfold cycleCount; omega
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 6 by decide +kernel)
  rw [six_sum r,e4,e2,e1]
  ring

theorem planes_eq (r : Regular D) :
    Nat.card (Plane D) = trivialCount D + skewCount D + cycleCount D := by
  simpa only [planeSum,tally_const,mul_one] using plane_sum r (fun _ => 1)

theorem weight_eq (r : Regular D) :
    tally (degree (D := D)) = 4 * trivialCount D + 2 * skewCount D + cycleCount D := by
  simpa only [planeSum,mul_one,one_mul,mul_comm] using plane_sum r (fun i => i)

end Gruppen2048.Binary.Fourth.Flat.Incidence
