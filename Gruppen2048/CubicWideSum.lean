module

public import Gruppen2048.CubicWideRange
public import Gruppen2048.CubicWideSeparate

/-! A sum over the actual solution subspaces for each chosen parent.
Both the number of last bases and the number of parent embeddings
have been cancelled before any numerical computation. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

open Datum Pairing

variable {d e h m : ℕ} {s : Family d e}

noncomputable def fibre (i : BaseTypes d e h) : ℕ :=
  Nat.card {t : Label.Types d e h // project t = i}

theorem mass_classes (A : Datum d e h) [Fintype (BaseTypes d e h)] :
    A.linearMass = ∑ i : BaseTypes d e h, fibre i * Nat.card (Arrows A i.out) := by
  classical
  rw [Finset.sum_eq_single A.baseClass]
  · obtain ⟨g,hg⟩ := (baseClass_eq A A.baseClass.out).mp (Quotient.out_eq _).symm
    rw [arrows_card (⟨g,hg⟩ : Arrows A A.baseClass.out),fibre,A.fiber_card,
      ← A.burnside,A.mass_eq_linearMass]
  · intro j _ hn
    have hz : IsEmpty (Arrows A j.out) := ⟨fun g =>
      hn ((Quotient.out_eq j).symm.trans g.property.baseClass_eq.symm)⟩
    rw [Nat.card_of_isEmpty,mul_zero]
  · simp

noncomputable def parentMass (s : Family d e) (h : ℕ) : ℕ :=
  let := Fintype.ofFinite (Planes s h)
  ∑ U : Planes s h, (datum U).linearMass

theorem parentMass_eq (s : Family d e) (h : ℕ) [Fintype (BaseTypes d e h)] :
    parentMass s h = ∑ i : BaseTypes d e h, fibre i * Nat.card (ParentMaps s i.out.s) := by
  let := Fintype.ofFinite (Planes s h)
  unfold parentMass
  simp only [mass_classes,parent_card,Finset.mul_sum]
  exact Finset.sum_comm

noncomputable def parentTotal (s : Family d e) (h : ℕ) : ℕ :=
  parentMass s h / Nat.card (ParentMaps s s)

open scoped Classical in
theorem parentTotal_eq (s : Family d e) (h : ℕ) [Fintype (BaseTypes d e h)] :
    parentTotal s h = ∑ i : BaseTypes d e h,
      if Nonempty (ParentMaps s i.out.s) then fibre i else 0 := by
  have hn : Nonempty (ParentMaps s s) := ⟨⟨1,movedSpace_one _⟩⟩
  have he (i : BaseTypes d e h) :
      fibre i * Nat.card (ParentMaps s i.out.s) =
        (if Nonempty (ParentMaps s i.out.s) then fibre i else 0) * Nat.card (ParentMaps s s) := by
    split
    · next hp => rw [automorphism_card hp.some]
    · next hp =>
        have : IsEmpty (ParentMaps s i.out.s) := not_nonempty_iff.mp hp
        rw [Nat.card_of_isEmpty,mul_zero,zero_mul]
  rw [parentTotal,parentMass_eq]
  simp only [he,← Finset.sum_mul,Nat.mul_div_cancel _ (Nat.card_pos (α := ParentMaps s s))]

theorem profile_parents (hs : d+e+h = 11) (hd : 0 < d) (he : 0 < e) (hh : 0 < h)
    {I : Type} [Fintype I] (r : I → Family d e)
    (hr : ∀ A : Datum d e h, ∃! j, Nonempty (ParentMaps (r j) A.s)) :
    profileCount [d,e,h] = ∑ j : I, parentTotal (r j) h := by
  classical
  let := Fintype.ofFinite (BaseTypes d e h)
  rw [profile_three hs hd he hh,card_total_fibers (project (d := d) (e := e) (h := h))]
  simp only [parentTotal_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨j,hj,hu⟩ := hr i.out
  rw [Finset.sum_eq_single j,ite_eq_left hj]
  · rfl
  · intro k _ hne
    exact ite_eq_right (fun hk => hne (hu k hk))
  · simp

variable {ps : Places} {rs : List (List ℕ)}

noncomputable def family (hp : GoodPlaces d m ps) {u : List ℕ}
    (hu : GoodRows e m u) : Family d e := (rows_exists hp hu).choose

theorem family_rows (hp : GoodPlaces d m ps) {u : List ℕ}
    (hu : GoodRows e m u) : SolveRows hp (family hp hu) u := (rows_exists hp hu).choose_spec

abbrev Idx (rs : List (List ℕ)) := {u // u ∈ rs}

theorem profile_rows (hs : d+e+h = 11) (hd : 0 < d) (he : 0 < e) (hh : 0 < h)
    (hp : GoodPlaces d m ps) (hg : ∀ r ∈ rs, GoodRows e m r)
    (hn : Separated d ps (solveTable d ps) rs)
    (hc : ∀ A : Datum d e h, ∃ r ∈ rs, ∃ P : First d, movedSpace P (middleSpace A.s) =
      Submodule.span F (vectors (coeffCodec hp) r)) [Fintype (Idx rs)] :
    profileCount [d,e,h] = ∑ j : Idx rs, parentTotal (family hp (hg j.val j.property)) h := by
  refine profile_parents hs hd he hh (fun j : Idx rs => family hp (hg j.val j.property)) ?_
  intro A
  obtain ⟨u,hu,P,hP⟩ := hc A
  have ht := family_rows hp (hg u hu)
  have heq := hP.trans (rows_middle hp ht).symm
  refine ⟨⟨u,hu⟩,⟨⟨P⁻¹,?_⟩⟩,?_⟩
  · rw [← heq,← movedSpace_mul,inv_mul_cancel,movedSpace_one]
  · rintro ⟨v,hv⟩ ⟨⟨Q,hQ⟩⟩
    refine Subtype.ext (hn v hv u hu (signature_eq hp (family_rows hp (hg v hv)) ht (P*Q) ?_))
    rw [movedSpace_mul,hQ,heq]

end Gruppen2048.Binary.Third.Wide
