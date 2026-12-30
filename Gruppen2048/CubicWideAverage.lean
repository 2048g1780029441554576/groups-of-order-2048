module

public import Gruppen2048.CubicWideEval

/-! Average a function invariant under translations by a subspace.
The additional columns need only span the quotient. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

open Pairing

variable {V : Type} [AddCommGroup V] [Module F V] {m : ℕ}

theorem average [Fintype V] (f : V → ℕ) (J : Submodule F V)
    (hf : ∀ x, ∀ t ∈ J, f (x+t) = f x) {k : ℕ} (u : Vec k →ₗ[F] V)
    (hu : LinearMap.range u ⊔ J = ⊤) :
    (∑ x, f x) * 2^k = Nat.card V * ∑ y, f (u y) := by
  have he (x : V) : (∑ y, f (u y + x)) = ∑ y, f (u y) := by
    obtain ⟨_,⟨z,rfl⟩,t,ht,rfl⟩ := Submodule.mem_sup.mp
      (show x ∈ LinearMap.range u ⊔ J by rw [hu]; exact Submodule.mem_top)
    simp only [← add_assoc,hf _ t ht,← map_add]
    exact Equiv.sum_comp (Equiv.addRight z) (fun y => f (u y))
  have hs (y : Vec k) : (∑ x, f (u y + x)) = ∑ x, f x :=
    Equiv.sum_comp (Equiv.addLeft (u y)) f
  calc
    _ = ∑ _y : Vec k, ∑ x, f x := by
      rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card,
        carrier_card_vec,mul_comm]
    _ = ∑ y, ∑ x, f (u y + x) := Finset.sum_congr rfl fun y _ => (hs y).symm
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [he,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]

noncomputable def wordMap (C : V ≃ₗ[F] Vec m) (ws : List ℕ) : Vec ws.length →ₗ[F] V :=
  liftCombine fun i => C.symm (unpack m ws[i.val]!)

theorem wordMap_apply (C : V ≃ₗ[F] Vec m) (ws : List ℕ) (x : ℕ) :
    wordMap C ws (unpack ws.length x) = C.symm (unpack m (applyBits ws x)) := by
  rw [unpack_applyBits (n := ws.length) rfl,map_sum]
  simp only [wordMap,liftCombine,map_smul]
  rfl

theorem wordMap_span (C : V ≃ₗ[F] Vec m) (ws : List ℕ) :
    LinearMap.range (wordMap C ws) = Submodule.span F (vectors C ws) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    change (∑ i, x i • C.symm (unpack m ws[i.val]!)) ∈ _
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨_,by rw [getElem!_pos ws i.val i.isLt]; exact List.getElem_mem i.isLt,
      C.apply_symm_apply _⟩
  · apply Submodule.span_le.mpr
    rintro v ⟨z,hz,hv⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hz
    refine ⟨unit ⟨i,hi⟩,?_⟩
    rw [wordMap,Interval.unit_single_id,liftCombine_single]
    apply C.injective
    rw [hv,C.apply_symm_apply]
    change unpack m ws[i]! = _
    rw [getElem!_pos ws i hi]

theorem average_words [Fintype V] (C : V ≃ₗ[F] Vec m) (f : V → ℕ) (J : Submodule F V)
    (hf : ∀ x, ∀ t ∈ J, f (x+t) = f x) (ws js : List ℕ)
    (hj : Submodule.span F (vectors C js) ≤ J) (hr : boundedRank m (ws ++ js) = m) :
    (∑ x, f x) * 2^ws.length = 2^m *
      ((List.range (2^ws.length)).map (fun i => f (C.symm (unpack m (applyBits ws i))))).sum := by
  have : Module.Finite F V := Module.Finite.equiv C.symm
  have hs : Submodule.span F (vectors C (ws ++ js)) = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top,C.finrank_eq,Interval.finrank_vec_frames,← vectors_rank,hr]
  rw [vectors_append,Submodule.span_union] at hs
  have hu : LinearMap.range (wordMap C ws) ⊔ J = ⊤ := by
    rw [wordMap_span]
    exact top_unique (hs.symm.le.trans (sup_le_sup_left hj _))
  rw [average f J hf _ hu,Nat.card_congr C.toEquiv,carrier_card_vec]
  simp only [← wordMap_apply,unpack_sum ws.length (fun x => f (wordMap C ws x))]

end Gruppen2048.Binary.Third.Wide
