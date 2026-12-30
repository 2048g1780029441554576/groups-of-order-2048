module

public import Gruppen2048.LayerRootJoin
public import Gruppen2048.CubicSmallCover
public import Gruppen2048.ChainPlaces

/-! A parent certificate valid for every height over the same list. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root

open Third Third.Pairing Third.Wide Third.Witness Third.Moment

variable {d n e h k m : ℕ} {ps : Places}

structure Parents (L : List Row) (s : Fin L.length → Family d e) : Prop where
  dim : ∀ i, Module.finrank F (solveSpace (s i)) = (L.get i).dim
  stab : ∀ i, Nat.card (Third.Wide.parent (s i)) ≤ (L.get i).stab
  sep : ∀ i j P, movedSpace P (middleSpace (s i)) = middleSpace (s j) → i = j
  all : ∀ t : Family d e, ∃ i P, movedSpace P (middleSpace (s i)) = middleSpace t

theorem parents (hp : GoodPlaces d n ps) (he : e ≤ n) (hd : d ≤ 6)
    (L : List Row) (s : Fin L.length → Family d e)
    (hr : ∀ i, SolveRows hp (s i) (L.get i).rs)
    (hL : L.all (checkRow d n e (tables d ps)) = true)
    (ha : L.Pairwise fun a b => Small.Cover.apart d ps a b = true)
    (hm : frames n e / frames e e ≤ (L.map (Small.Cover.mass d)).sum) :
    Parents L s := by
  classical
  have hrow (i : Fin L.length) := checkRow_sound hp hd (List.all_eq_true.mp hL _ (L.get_mem i))
  choose f hf hstab hdim hsig hpos using hrow
  have eq (i) : middleSpace (s i) = middleSpace (f i) :=
    (rows_middle hp (hr i)).trans (rows_middle hp (hf i)).symm
  have hs (i : Fin L.length) : Nat.card (Third.Wide.parent (s i)) ≤ (L.get i).stab := by
    change Nat.card {P : First d // movedSpace P (middleSpace (s i)) = middleSpace (s i)} ≤ _
    rw [eq]
    exact hstab i
  have hn (i j : Fin L.length) (hij : i < j) :=
    Small.Cover.apart_sound hp hd (hf i) (hf j) (hdim i) (hdim j) (hsig i) (hsig j)
      (List.pairwise_iff_get.mp ha i j hij)
  have hu (i j : Fin L.length) (P : First d)
      (hx : movedSpace P (middleSpace (s i)) = middleSpace (s j)) : i = j := by
    rw [eq,eq] at hx
    rcases lt_trichotomy i j with hl|he|hl
    · exact (hn i j hl P hx).elim
    · exact he
    · apply (hn j i hl P⁻¹ _).elim
      rw [← hx,← movedSpace_mul,inv_mul_cancel,movedSpace_one]
  refine ⟨fun i => (solve_finrank_middle 1 ((movedSpace_one _).trans (eq i))).trans
    (hdim i),hs,hu,?_⟩
  let R (i : Fin L.length) : Middle d e := ⟨middleSpace (s i),middle_finrank _⟩
  let c (i : Fin L.length) := Small.Cover.mass d (L.get i)
  have hc (i) : c i * Nat.card (MulAction.stabilizer (First d) (R i)) ≤
      Nat.card (First d) := by
    have hg : Nat.card (MulAction.stabilizer (First d) (R i)) = Nat.card (Third.Wide.parent (s i)) :=
      Nat.card_congr (Equiv.subtypeEquivRight fun _ =>
        ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩)
    rw [hg,show Nat.card (First d) = frames d d from basis_count d]
    dsimp only [c,Small.Cover.mass]
    rw [
      ← framesCalc_eq]
    exact (Nat.mul_le_mul_left _ (hs i)).trans (Nat.div_mul_le_self _ _)
  have hw : (∑ᶠ _ : Middle d e, (1 : ℕ)) ≤ ∑ i, c i * 1 := by
    let := Fintype.ofFinite (Middle d e)
    have ht : (L.map (Small.Cover.mass d)).sum = ∑ i, c i := by
      rw [← Fin.sum_univ_getElem]
      exact Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun i => by simp [c]
    rw [finsum_eq_sum_of_fintype]
    simpa [← Nat.card_eq_fintype_card,Small.middle_count hp he,ht] using hm
  intro t
  obtain ⟨i,P,hP⟩ := Moment.orbit_cover (G := First d) (fun _ : Middle d e => 1)
    (fun _ _ => rfl) R c (fun i j Q hQ => hu i j Q (congrArg Subtype.val hQ))
    hc hw ⟨middleSpace t,middle_finrank _⟩ one_ne_zero
  exact ⟨i,P,congrArg Subtype.val hP⟩

theorem Parents.complete {L : List Row} {s : Fin L.length → Family d e}
    (b : Parents L s) {a : Fin m → Frame d e h k}
    (ho : ∀ i, h ≤ (L.get i).dim → Orb.Over a (s i)) : All a := by
  intro t
  obtain ⟨i,P,hP⟩ := b.all t.1.s
  have hl := t.1.solve_bound
  rw [← solve_finrank_middle P hP,b.dim] at hl
  exact (ho i hl).transport P hP t.2

#print axioms parents
#print axioms Parents.complete

end Gruppen2048.Binary.Fourth.Layer.Root
