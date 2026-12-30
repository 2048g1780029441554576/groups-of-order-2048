module

public import Gruppen2048.CubicMomentSpace
public import Mathlib.Algebra.BigOperators.Finprod

/-! Die Dreiecksrekursion zwischen der Gesamtzahl der Lösungen bei
beliebigen Zeilen und den Momenten über die Zeilenräume. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Moment

open Gruppen2048.Binary.Third.Interval

variable {d e f h : ℕ}

/-- Alle Zeilen zusammen mit allen h-wertigen Lösungen. -/
noncomputable def total (d e h : ℕ) : ℕ :=
  Nat.card {z : Rows d e × Pairs d e h // Sat z.1 z.2}

/-- Die f-dimensionalen Räume quadratischer Formen. -/
abbrev Middle (d f : ℕ) := {E : Submodule F (Coeffs d) // Module.finrank F E = f}

/-- Das h-te Moment M_h(f) der Größe 2^dim T(E). -/
noncomputable def moment (d f h : ℕ) : ℕ := ∑ᶠ E : Middle d f, 2^(h * dimT E.val)

theorem rowMap_injective : Function.Injective (rowMap (d := d) (e := e)) := by
  intro a b hab
  funext p i
  exact congrFun (congrFun
    (LinearMap.congr_fun hab (LinearMap.pi fun _ => LinearMap.proj i)) p) 0

/-- Anzahl der Zeilentupel mit gegebenem Zeilenraum. -/
theorem rows_card (e : ℕ) (E : Submodule F (Coeffs d)) :
    Nat.card {c : Rows d e // rowSpace c = E} = frames e (Module.finrank F E) := by
  rw [← range_card e E]
  let b : Vec e ≃ₗ[F] (Vec e →ₗ[F] Vec 1) := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_linearMap,finrank_vec_frames,finrank_vec_frames,mul_one])
  let g : Rows d e → (Vec e →ₗ[F] Coeffs d) := fun c => (rowMap c).comp b.toLinearMap
  have hi : Function.Injective g := by
    intro a c hac
    refine rowMap_injective (LinearMap.ext fun U => ?_)
    have hh := LinearMap.congr_fun hac (b.symm U)
    change rowMap a (b (b.symm U)) = rowMap c (b (b.symm U)) at hh
    rwa [b.apply_symm_apply] at hh
  have : Finite (Vec e →ₗ[F] Coeffs d) := Module.finite_of_finite F
  have hb : Function.Bijective g := by
    refine (Nat.bijective_iff_injective_and_card g).mpr ⟨hi,?_⟩
    rw [Module.natCard_eq_pow_finrank (K := F),
      Module.natCard_eq_pow_finrank (K := F) (V := Vec e →ₗ[F] Coeffs d)]
    congr 1
    rw [Module.finrank_linearMap,Module.finrank_pi_fintype,Module.finrank_pi_fintype]
    simp [mul_comm,Module.finrank_pi_fintype]
  have hr (c : Rows d e) : LinearMap.range (g c) = rowSpace c := by
    change LinearMap.range ((rowMap c).comp b.toLinearMap) = _
    rw [LinearMap.range_comp,LinearEquiv.range,Submodule.map_top]
    rfl
  exact Nat.card_congr ((Equiv.ofBijective g hb).subtypeEquiv fun c => by
    rw [Equiv.ofBijective_apply,hr])

theorem total_eq (d e h : ℕ) :
    total d e h = ∑ f ∈ Finset.range (e+1),
      frames e f * 2^(h*(e-f)*(d+1)) * moment d f h := by
  classical
  let : Fintype (Submodule F (Coeffs d)) := Fintype.ofFinite _
  let G : Submodule F (Coeffs d) → ℕ := fun E =>
    2^(h*(e-Module.finrank F E)*(d+1)) * 2^(h * dimT E)
  have h1 : total d e h = ∑ c : Rows d e, G (rowSpace c) := by
    have a : {z : Rows d e × Pairs d e h // Sat z.1 z.2} ≃
        Σ c : Rows d e, solveGen c h := {
      toFun := fun z => ⟨z.val.1,z.val.2,z.property⟩
      invFun := fun z => ⟨(z.1,z.2.val),z.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    rw [total,Nat.card_congr a,Nat.card_sigma]
    exact Finset.sum_congr rfl fun c _ => solveGen_card_space c h
  have h2 : total d e h = ∑ E : Submodule F (Coeffs d), frames e (Module.finrank F E) * G E := by
    rw [h1,← Finset.sum_fiberwise Finset.univ (fun c : Rows d e => rowSpace c)]
    refine Finset.sum_congr rfl fun E _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => G E) (fun c hc => by
      rw [(Finset.mem_filter.mp hc).2]),Finset.sum_const,smul_eq_mul,← rows_card e E,
      Nat.card_eq_fintype_card,Fintype.card_subtype]
  have h3 : ∑ E : Submodule F (Coeffs d), frames e (Module.finrank F E) * G E =
      ∑ E ∈ Finset.univ.filter (fun E : Submodule F (Coeffs d) => Module.finrank F E ∈ Finset.range (e+1)),
        frames e (Module.finrank F E) * G E := by
    refine (Finset.sum_filter_of_ne fun E _ hE => ?_).symm
    rw [Finset.mem_range]
    by_contra hn
    exact hE (by rw [frames_zero (by omega),zero_mul])
  rw [h2,h3,← Finset.sum_fiberwise_of_maps_to (t := Finset.range (e+1))
    (g := fun E : Submodule F (Coeffs d) => Module.finrank F E)
    (fun E hE => (Finset.mem_filter.mp hE).2)]
  refine Finset.sum_congr rfl fun f hf => ?_
  let : Fintype (Middle d f) := Fintype.ofFinite _
  rw [moment,finsum_eq_sum_of_fintype,Finset.mul_sum,
    ← Finset.sum_subtype (Finset.univ.filter fun E : Submodule F (Coeffs d) =>
        Module.finrank F E = f) (fun E => by simp)
      (fun E => frames e f * 2^(h*(e-f)*(d+1)) * 2^(h*dimT E)),Finset.filter_filter]
  refine Finset.sum_congr ?_ fun E hE => ?_
  · ext E
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun hE => hE.2,fun hE => ⟨hE.symm ▸ hf,hE⟩⟩
  · rw [(Finset.mem_filter.mp hE).2]
    simp only [G]
    rw [(Finset.mem_filter.mp hE).2]
    ring

end Gruppen2048.Binary.Third.Moment
