module

public import Gruppen2048.CubicSmallTinted

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Tint

open Pairing Wide Witness Cover

variable {d n e z : ℕ} {ps : Places} {L : List Item} {a b v : ℕ}

open Moment

theorem check_sound (hp : GoodPlaces d n ps) (hd : d ≤ 6) {x : Item}
    (h : check d n e ps x = true) :
    GoodRows e n x.1.rs ∧ basic d n e (tables d ps) x.1 = true ∧
    stamp d e x.1 = x.2.1 ∧ (x.2.2.1 = 0 ∨ ink d e x.1 = x.2.2.1) ∧
    ∃ s : Family d e, SolveRows hp s x.1.rs ∧ Nat.card (parent s) ≤ x.1.stab ∧
      Module.finrank F (solveSpace s) = x.1.dim ∧ cubes s = x.1.sig := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq] at h
  obtain ⟨⟨⟨hb,ht⟩,hi⟩,hc⟩ := h
  have hw : x.2.2.1 = 0 ∨ ink d e x.1 = x.2.2.1 := by
    refine hi.imp_right fun h => ?_
    rw [← h.2,← beq_iff_eq.mp h.1]
    rfl
  have hb' := hb
  simp only [basic,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq,List.all_eq_true] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h9⟩,h10⟩ := hb
  have hg : GoodRows e n x.1.rs := ⟨h1,h2,h3⟩
  let s := family hp hg
  have hs : SolveRows hp s x.1.rs := family_rows hp hg
  have hcol {u : ℕ} (hu : u < 2^d) : shadeOf x.1.colors u = shade s (unpack d u) := by
    rw [← h4]
    exact code_shade hp hs hd hu
  have hval (u : ℕ) (hu : u < 2^d) : valueOf x.1.words u < 2^e ∧
      unpack e (valueOf x.1.words u) = quad s (unpack d u) := by
    rw [← sameList_eq h5]
    exact (Cross.paint_matches hp hd hs u hu).2
  refine ⟨hg,hb',ht,hw,s,hs,?_,?_,?_⟩
  · have aux (cv : Vec d → ℕ) (hcv : ∀ u < 2^d, shadeOf (palette x) u = cv (unpack d u))
        (hk : ∀ P ∈ parent s, Keeps cv (quad s) P) : Nat.card (parent s) ≤ x.1.stab := by
      have hh := chain_bound hcv hval (parent s) hk x.1.deep x.1.steps h6 [0] (by
        intro u hu
        rw [List.mem_singleton.mp hu]
        exact Nat.two_pow_pos _) (List.mem_singleton.mpr rfl) (by rw [hc]; exact h7.ne') [] (by
        intro P _ u hu
        rw [List.mem_singleton.mp hu,unpack_zero,map_zero])
      rw [hc] at hh
      refine le_trans (le_of_eq (Nat.card_congr ?_)) hh
      exact Equiv.subtypeEquivRight fun P => ⟨fun h => ⟨h,by simp⟩,fun h => h.1⟩
    unfold palette at *
    split at aux
    · next h =>
      have hn : x.2.2.1 ≠ 0 := fun h0 => by simp [Nat.beq_eq.mpr h0] at h
      refine aux (localMass s) (fun u hu => ?_) ?_
      · rw [← hw.resolve_left hn]
        exact ink_eq hp hd hs hb' hu
      · intro P hP
        obtain ⟨Q,hq⟩ := (middle_match_iff _ _ _).mp hP
        exact ⟨fun u => (local_move hq u).symm,Q,hq⟩
    · exact aux (shade s) (fun _ hu => hcol hu) (fun P hP => stab_keeps P hP)
  · rw [solve_finrank_dim hp hs]
    exact h9
  · rw [cubes,unpack_sum,← h10]
    refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
    rw [hcol (List.mem_range.mp hu)]

set_option Elab.async false
set_option maxHeartbeats 260000 in
theorem Block.profile (hg0 : GoodPlaces d n ps) (hd0 : d ≤ 6) (he0 : e ≤ n)
    (hz : d+e+z = 11) (pd : 0 < d) (pe : 0 < e) (pz : 0 < z)
    (h : Block d n e ps L a b v) (hm : frames n e / frames e e ≤ v) :
    profileCount [d,e,z] = ((rows L).map (contribution hg0 e z)).sum := by
  let r (i : Fin L.length) := (L.get i).1
  have hc (i : Fin L.length) := check_sound hg0 hd0
    (List.all_eq_true.mp h.valid _ (L.get_mem i))
  have hg (i : Fin L.length) := (hc i).1
  let f (i : Fin L.length) := family hg0 (hg i)
  have hf (i : Fin L.length) : SolveRows hg0 (f i) (r i).rs :=
    family_rows hg0 (hg i)
  have hw (i : Fin L.length) := (hc i).2.2.2.2
  choose g hs hb hd ht using hw
  have hn (i j : Fin L.length) (hij : i < j) (P : First d) :
      movedSpace P (middleSpace (g i)) ≠ middleSpace (g j) := by
    have hm (l : Fin L.length) : (L.get l).2.1 = moment (g l) :=
      (hc l).2.2.1.symm.trans (stamp_eq hg0 hd0 (hs l) (hc l).2.1)
    exact separate_sound (x := L.get i) (y := L.get j) hg0 hd0 (hs i) (hs j)
      (hd i) (hd j) (ht i) (ht j) (hm i) (hm j) (hc i).2.2.2.1 (hc j).2.2.2.1 (hc i).2.1 (hc j).2.1
      (List.pairwise_iff_get.mp h.distinct i j hij) P
  have hu (i j : Fin L.length) (P : First d)
      (he : movedSpace P (middleSpace (g i)) = middleSpace (g j)) : i = j := by
    rcases lt_trichotomy i j with hl|heq|hl
    · exact (hn i j hl P he).elim
    · exact heq
    · apply (hn j i hl P⁻¹ _).elim
      rw [← he,← movedSpace_mul,inv_mul_cancel,movedSpace_one]
  have hi (i : Fin L.length) : Cover.mass d (r i) * Nat.card (parent (g i)) ≤ frames d d := by
    rw [Cover.mass,← Moment.framesCalc_eq]
    exact (Nat.mul_le_mul_left _ (hb i)).trans (Nat.div_mul_le_self _ _)
  have eq (z : Item → ℕ) : (L.map z).sum = ∑ i, z (L.get i) := by
    rw [← Fin.sum_univ_getElem]
    exact Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun i => by simp
  rw [← h.sum,eq] at hm
  rw [count_exact hg0 he0 hz pd pe pz
    g (fun i => Cover.mass d (r i)) hu hi hm,rows,List.map_map,eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  change parentTotal (g i) z = contribution hg0 e z (r i).rs
  rw [contribution,dite_eq_left (hg i)]
  exact same_total ((rows_middle hg0 (hs i)).trans (rows_middle hg0 (hf i)).symm) z

#print axioms Block.profile

end Gruppen2048.Binary.Third.Small.Tint
