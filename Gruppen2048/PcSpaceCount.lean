module

public import Gruppen2048.PcSpaceFixed
public import Gruppen2048.PcSpaceRange
public import Gruppen2048.PcSpaceSplit
public import Gruppen2048.PcSpaceProjection

/-!
# Zählen der Unterräume, die eine verbotene Gerade vermeiden

Die Differenz zweier aufeinanderfolgender Bahnenzahlen aller linearen
Abbildungen zählt die Unterräume eines festen Rangs. Die Unterräume, die
den eindimensionalen Kern enthalten, lassen sich anschließend über ihre
Bilder im Quotienten abziehen.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {A : Type} [Group A] {d e : ℕ}

theorem orbits_step (ρ : A →* BasisChange d) (k : ℕ) :
    allOrbits ρ (k+1) = allOrbits ρ k + number ρ (fun U => rankOf U = k+1) := by
  rw [range_orbits, range_orbits, number_succ]

theorem orbits_by_mass [Fintype A] (ρ : A →* BasisChange d) (k : ℕ) :
    allOrbits ρ k = fixedSum ρ k / (Nat.card A * frames k k) := by
  have hp : 0 < frames k k := by
    letI := finite_basis k
    rw [← basis_count]
    exact Nat.card_pos
  rw [fixedSum_eq,Nat.mul_div_cancel _ (Nat.mul_pos Nat.card_pos hp)]

theorem kernel_invariant (ρ : A →* BasisChange d) (σ : A →* BasisChange e)
    (π : Vec d →ₗ[F] Vec e) (he : ∀ a v, π (ρ a v) = σ a (π v))
    (a : A) (U W : Plane d) (h : ∀ v, v ∈ U ↔ ρ a v ∈ W) :
    π.ker ≤ U ↔ π.ker ≤ W := by
  have hz (v : Vec d) : ρ a v ∈ π.ker ↔ v ∈ π.ker := by
    rw [LinearMap.mem_ker,LinearMap.mem_ker,he,map_eq_zero_iff _ (σ a).injective]
  constructor
  · intro hu w hw
    obtain ⟨v,rfl⟩ := (ρ a).surjective w
    exact (h v).mp (hu ((hz v).mp hw))
  · intro hw v hv
    exact (h v).mpr (hw ((hz v).mpr hv))

theorem avoids_iff (L U : Plane d) (hl : rankOf L = 1) :
    (¬ L ≤ U) ↔ Disjoint L U := by
  constructor
  · intro hn
    rw [disjoint_iff]
    by_contra ht
    have hp : 0 < rankOf (L ⊓ U) := Nat.pos_of_ne_zero (fun he => ht (Submodule.finrank_eq_zero.mp he))
    have hx : L ⊓ U = L := Submodule.eq_of_le_of_finrank_le inf_le_left (by
      change rankOf L ≤ rankOf (L ⊓ U)
      omega)
    exact hn (inf_eq_left.mp hx)
  · intro hd h
    have ht : L = ⊥ := (inf_eq_left.mpr h).symm.trans (disjoint_iff.mp hd)
    have h0 : rankOf L = 0 := Submodule.finrank_eq_zero.mpr ht
    omega

theorem transverse (ρ : A →* BasisChange d) (σ : A →* BasisChange e)
    (π : Vec d →ₗ[F] Vec e) (hs : Function.Surjective π)
    (he : ∀ a v, π (ρ a v) = σ a (π v)) (hl : rankOf π.ker = 1) (k : ℕ) :
    number ρ (fun U => rankOf U = k+2 ∧ Disjoint π.ker U) =
      (allOrbits ρ (k+2) - allOrbits ρ (k+1)) -
        (allOrbits σ (k+1) - allOrbits σ k) := by
  have hc := containing_kernel ρ σ π hs he (k+1)
  rw [hl] at hc
  have h := number_split ρ (fun U => rankOf U = k+2) (fun U => π.ker ≤ U)
    (kernel_invariant ρ σ π he)
  rw [hc] at h
  have ha := orbits_step ρ (k+1)
  have hb := orbits_step σ k
  rw [number_congr ρ (P := fun U => rankOf U = k+2 ∧ Disjoint π.ker U)
    (R := fun U => rankOf U = k+2 ∧ ¬ π.ker ≤ U)
    (fun U => and_congr_right fun _ => (avoids_iff π.ker U hl).symm)]
  rw [ha,hb,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,h,Nat.add_sub_cancel_left]

end Gruppen2048.Binary.Space
