module

public import Gruppen2048.CubicSmallTotals

/-! A Gaussian mass certificate for all middle spaces. Families with
solution dimension below the height need only a zero certificate. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small

open Pairing Wide Moment

variable {d n e h k : ℕ} {ps : Places} {rs : List (List ℕ)}

theorem middle_count (hp : GoodPlaces d n ps) (he : e ≤ n) :
    Nat.card (Moment.Middle d e) = frames n e / frames e e := by
  have hn : Module.finrank F (Coeffs d) = n :=
    (coeffCodec hp).finrank_eq.trans (Interval.finrank_vec_frames n)
  rw [← hn, ← Interval.planes_id (V := Coeffs d) e (he.trans_eq hn.symm)]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun U =>
    ⟨fun hU => ⟨Interval.stable_id U,hU⟩,fun hU => hU.2⟩)

theorem count_exact (hp : GoodPlaces d n ps) (he : e ≤ n)
    (hs : d+e+h = 11) (hd : 0 < d) (he' : 0 < e) (hh : 0 < h)
    {I : Type} [Fintype I] (r : I → Family d e) (c : I → ℕ)
    (hsep : ∀ i j (P : First d), movedSpace P (middleSpace (r i)) = middleSpace (r j) → i = j)
    (hc : ∀ i, c i * Nat.card (parent (r i)) ≤ frames d d)
    (hm : frames n e / frames e e ≤ ∑ i, c i) :
    profileCount [d,e,h] = ∑ i, parentTotal (r i) h := by
  classical
  let R (i : I) : Moment.Middle d e := ⟨middleSpace (r i),middle_finrank _⟩
  have ha (i : I) : c i * Nat.card (MulAction.stabilizer (First d) (R i)) ≤
      Nat.card (First d) := by
    have hg : Nat.card (MulAction.stabilizer (First d) (R i)) = Nat.card (parent (r i)) :=
      Nat.card_congr (Equiv.subtypeEquivRight fun _ =>
        ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩)
    rw [hg,show Nat.card (First d) = frames d d from basis_count d]
    exact hc i
  have hw : (∑ᶠ _ : Moment.Middle d e, (1 : ℕ)) ≤ ∑ i, c i * 1 := by
    let := Fintype.ofFinite (Moment.Middle d e)
    rw [finsum_eq_sum_of_fintype]
    simpa [← Nat.card_eq_fintype_card,middle_count hp he] using hm
  refine profile_parents hs hd he' hh r ?_
  intro A
  obtain ⟨i,P,hP⟩ := orbit_cover (G := First d) (fun _ : Moment.Middle d e => 1)
    (fun _ _ => rfl) R c (fun i j Q hQ => hsep i j Q (congrArg Subtype.val hQ))
    ha hw ⟨middleSpace A.s, middle_finrank _⟩ one_ne_zero
  have hP' : movedSpace P (middleSpace (r i)) = middleSpace A.s := congrArg Subtype.val hP
  refine ⟨i,⟨⟨P,hP'⟩⟩,?_⟩
  rintro j ⟨⟨Q,hQ⟩⟩
  apply hsep j i (P⁻¹*Q)
  change movedSpace Q (middleSpace (r j)) = middleSpace A.s at hQ
  rw [movedSpace_mul, hQ, ← hP', ← movedSpace_mul, inv_mul_cancel, movedSpace_one]

theorem Result.exact (hp : GoodPlaces d n ps) (he : e ≤ n)
    (hs : d+e+h = 11) (hd : 0 < d) (he' : 0 < e) (hh : 0 < h)
    (hv : Result hp e h rs k) (c : List ℕ → ℕ)
    (hsep : ∀ i j : Fin rs.length, ∀ P : First d,
      movedSpace P (Submodule.span F (vectors (coeffCodec hp) (rs.get i))) =
        Submodule.span F (vectors (coeffCodec hp) (rs.get j)) → i = j)
    (hc : ∀ r ∈ rs, c r * Nat.card {P : First d //
      movedSpace P (Submodule.span F (vectors (coeffCodec hp) r)) =
        Submodule.span F (vectors (coeffCodec hp) r)} ≤ frames d d)
    (hm : frames n e / frames e e ≤ (rs.map c).sum) :
    profileCount [d,e,h] = k := by
  let f (i : Fin rs.length) := family hp (hv.1 _ (rs.get_mem i))
  have hf (i : Fin rs.length) : middleSpace (f i) =
      Submodule.span F (vectors (coeffCodec hp) (rs.get i)) :=
    rows_middle hp (family_rows hp (hv.1 _ (rs.get_mem i)))
  have eq (g : List ℕ → ℕ) : (rs.map g).sum = ∑ i, g (rs.get i) := by
    rw [← Fin.sum_univ_getElem]
    exact Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun i => by simp
  rw [count_exact hp he hs hd he' hh f (fun i => c (rs.get i)) (by
    intro i j P; rw [hf,hf]; exact hsep i j P) (by
    intro i
    change c _ * Nat.card {P : First d // movedSpace P (middleSpace (f i)) = middleSpace (f i)} ≤ _
    rw [hf]
    exact hc _ (rs.get_mem i)) (by rw [eq] at hm; exact hm), ← hv.2, eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [contribution, dite_eq_left (hv.1 _ (rs.get_mem i))]

theorem Result.zero (hp : GoodPlaces d n ps)
    (hg : ∀ r ∈ rs, GoodRows e n r)
    (hl : ∀ r ∈ rs, solveDim d (solveTable d ps) r < h) : Result hp e h rs 0 := by
  refine ⟨hg, List.sum_eq_zero fun x hx => ?_⟩
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
  rw [contribution, dite_eq_left (hg r hr)]
  let s := family hp (hg r hr)
  have he : Module.finrank F (solveSpace s) < h :=
    (solve_finrank_dim hp (family_rows hp (hg r hr))).trans_lt (hl r hr)
  have : IsEmpty (Planes s h) := ⟨fun U =>
    (lt_irrefl h) (lt_of_eq_of_lt U.property.symm ((Submodule.finrank_le _).trans_lt he))⟩
  change parentTotal s h = _
  simp [parentTotal,parentMass]

#print axioms Result.exact
#print axioms Result.zero

end Gruppen2048.Binary.Third.Small
