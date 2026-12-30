module

public import Gruppen2048.CubicReframe
public import Gruppen2048.CubicPlanesId
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Anzahl der linearen Abbildungen mit vorgegebenem Bild. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Moment

open Gruppen2048.Binary.Third.Interval

variable {n f : ℕ} {V : Type} [AddCommGroup V] [Module F V]

/-- Eine Familie von Funktionalen ist genau dann unabhängig, wenn sie
zusammen den ganzen Koordinatenraum treffen. -/
theorem forms_onto_iff (b : Fin f → Module.Dual F (Vec n)) :
    Function.Surjective (LinearMap.pi b) ↔ LinearIndependent F b := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hs g hg i
    obtain ⟨x,hx⟩ := hs (Pi.single i 1)
    have hh := LinearMap.congr_fun hg x
    rw [LinearMap.sum_apply] at hh
    have hb (j : Fin f) : b j x = (Pi.single i 1 : Fin f → F) j := congrFun hx j
    simpa [hb,Pi.single_apply] using hh
  · intro hi
    rw [← LinearMap.range_eq_top]
    by_contra hn
    obtain ⟨l,hl,hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
    refine hl (LinearMap.ext fun v => ?_)
    have he (y : Vec f) : l y = ∑ i, l (Pi.single i 1) * y i := by
      conv_lhs => rw [← Finset.univ_sum_single y,map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hs : (Pi.single i (y i) : Fin f → F) = y i • Pi.single i 1 := by
        rw [← Pi.single_smul,smul_eq_mul,mul_one]
      rw [hs,map_smul,smul_eq_mul,mul_comm]
    have hz := hi (fun i => l (Pi.single i 1)) (LinearMap.ext fun x => by
      rw [LinearMap.sum_apply]
      have hh : l (LinearMap.pi b x) = 0 := hle (LinearMap.mem_range_self _ x)
      rw [he] at hh
      exact hh)
    rw [he]
    exact Finset.sum_eq_zero fun i _ => by rw [hz i,zero_mul]

theorem frames_zero {n f : ℕ} (h : n < f) : frames n f = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.mpr h) (Nat.sub_self _)

theorem onto_card (n f : ℕ) :
    Nat.card {X : Vec n →ₗ[F] Vec f // Function.Surjective X} = frames n f := by
  have e : {X : Vec n →ₗ[F] Vec f // Function.Surjective X} ≃
      {b : Fin f → Module.Dual F (Vec n) // LinearIndependent F b} := {
    toFun := fun X => ⟨fun i => (LinearMap.proj i).comp X.val,
      (forms_onto_iff _).mp X.property⟩
    invFun := fun b => ⟨LinearMap.pi b.val,(forms_onto_iff _).mpr b.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  have hd : Module.finrank F (Module.Dual F (Vec n)) = n := by
    rw [Subspace.dual_finrank_eq,finrank_vec_frames]
  by_cases h : f ≤ n
  · have : Finite (Module.Dual F (Vec n)) := space_finite
    let : Fintype (Module.Dual F (Vec n)) := Fintype.ofFinite _
    have hh := card_linearIndependent (K := F) (V := Module.Dual F (Vec n))
      (h.trans_eq hd.symm)
    rw [hd,show Fintype.card F = 2 from ZMod.card 2] at hh
    exact hh.trans (Fin.prod_univ_eq_prod_range (fun i => (2^n - 2^i : ℕ)) f)
  · rw [frames_zero (Nat.lt_of_not_le h)]
    have : IsEmpty {b : Fin f → Module.Dual F (Vec n) // LinearIndependent F b} := by
      refine ⟨fun b => h ?_⟩
      have hh := b.property.fintype_card_le_finrank
      rwa [Fintype.card_fin,hd] at hh
    exact Nat.card_of_isEmpty

/-- Abbildungen mit Bild W. Ist W zu groß, so ist die Anzahl null. -/
theorem range_card [Module.Finite F V] (n : ℕ) (W : Submodule F V) :
    Nat.card {X : Vec n →ₗ[F] V // LinearMap.range X = W} =
      frames n (Module.finrank F W) := by
  rw [← onto_card]
  let a : W ≃ₗ[F] Vec (Module.finrank F W) :=
    LinearEquiv.ofFinrankEq _ _ (finrank_vec_frames _).symm
  refine Nat.card_congr {
    toFun := fun X => ⟨a.toLinearMap.comp
        (X.val.codRestrict W fun x => X.property.le (LinearMap.mem_range_self _ x)),?_⟩
    invFun := fun Y => ⟨W.subtype.comp (a.symm.toLinearMap.comp Y.val),?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro y
    obtain ⟨w,rfl⟩ := a.surjective y
    obtain ⟨x,hx⟩ : w.val ∈ LinearMap.range X.val := X.property.ge w.property
    exact ⟨x,congrArg a (Subtype.ext hx)⟩
  · apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact (a.symm (Y.val x)).property
    · intro w hw
      obtain ⟨x,hx⟩ := Y.property (a ⟨w,hw⟩)
      refine ⟨x,?_⟩
      change (a.symm (Y.val x)).val = w
      rw [hx,a.symm_apply_apply]
  · intro X
    refine Subtype.ext (LinearMap.ext fun x => ?_)
    exact congrArg Subtype.val (a.symm_apply_apply _)
  · intro Y
    refine Subtype.ext (LinearMap.ext fun x => ?_)
    exact a.apply_symm_apply _

end Gruppen2048.Binary.Third.Moment
