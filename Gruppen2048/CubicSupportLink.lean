module

public import Gruppen2048.CubicSupportCert
public import Gruppen2048.CubicWitnessParents6

/-! Übergang von der angepassten Basis zur Liste der 1.070 Eltern. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Support

open Pairing Wide Wide.Three Moment Witness

variable {d e : ℕ}

/-- Gleichwertige Eltern haben gleich viele Nachkommen. -/
theorem total_congr {s t : Family d e} (h : ℕ) (hm : Nonempty (ParentMaps s t)) :
    parentTotal s h = parentTotal t h := by
  classical
  let := Fintype.ofFinite (Datum.BaseTypes d e h)
  obtain ⟨⟨P,hP⟩⟩ := hm
  rw [parentTotal_eq,parentTotal_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : movedSpace P⁻¹ (middleSpace t) = middleSpace s := by
    rw [← hP,← movedSpace_mul,inv_mul_cancel,movedSpace_one]
  have : Nonempty (ParentMaps s i.out.s) ↔ Nonempty (ParentMaps t i.out.s) := by
    constructor
    · rintro ⟨⟨Q,hQ⟩⟩
      exact ⟨⟨Q*P⁻¹,by rw [movedSpace_mul,hi,hQ]⟩⟩
    · rintro ⟨⟨Q,hQ⟩⟩
      exact ⟨⟨Q*P,by rw [movedSpace_mul,hP,hQ]⟩⟩
  simp only [this]

theorem parent_congr {s t : Family d e} (hm : Nonempty (ParentMaps s t)) :
    Nat.card (parent s) = Nat.card (parent t) := by
  obtain ⟨⟨P,hP⟩⟩ := hm
  have hi : movedSpace P⁻¹ (middleSpace t) = middleSpace s := by
    rw [← hP,← movedSpace_mul,inv_mul_cancel,movedSpace_one]
  refine Nat.card_congr
    { toFun := fun Q => ⟨P*Q.val*P⁻¹,?_⟩
      invFun := fun Q => ⟨P⁻¹*Q.val*P,?_⟩
      left_inv := fun Q => Subtype.ext (by simp [mul_assoc])
      right_inv := fun Q => Subtype.ext (by simp [mul_assoc]) }
  · change movedSpace _ _ = _
    rw [movedSpace_mul,movedSpace_mul,hi,show movedSpace Q.val _ = _ from Q.property,hP]
  · change movedSpace _ _ = _
    rw [movedSpace_mul,movedSpace_mul,hP,show movedSpace Q.val _ = _ from Q.property,hi]

def linkOk (r n e : ℕ) (ps : Places) (T : ℕ) (R : Row) (K : Kern) (p : List ℕ) : Bool :=
  matOk (r+n) p && decide (GoodRows e 21 K.rs) && Nat.beq R.stab K.stab &&
    quadOk e (fast r n ps T p) R.rs K.rs (units e)

variable {r n k : ℕ} {ps : Places} {T : ℕ} {K : Kern} {cs : List (List ℕ)} {us : List ℕ}

theorem link_total (h6 : r+n = 6) (hp : GoodPlaces (r+n) 21 ps)
    (hT : (List.range 64).all (lookOk T ps) = true) {s : Family (r+n) e} {R : Row}
    (hr : SolveRows hp s R.rs) (hst : Nat.card (parent s) = R.stab) {p : List ℕ}
    (hl : linkOk r n e ps T R K p = true)
    (hcs : ∀ c ∈ cs, GoodMatrix n c) (hul : us.length = cs.length)
    (hcl : ClassList (representatives n cs us)) {Rs : List Rep}
    (h : kernOk r n e k ps T (solveTable (r+n) ps) K cs (Rs.map Rep.cls) = true) {v : ℕ}
    (hv : Piece r n e k ps T K cs us Rs v) :
    parentTotal s 2 = v / K.stab := by
  simp only [linkOk,Bool.and_eq_true] at hl
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := hl
  obtain ⟨t,ht⟩ := rows_exists hp (of_decide_eq_true h2)
  have hP := mat_ok h1
  rw [fast_eq h6 hp hT hP.1] at h4
  have hm : Nonempty (ParentMaps s t) :=
    ⟨⟨_,(middle_match_iff s t _).mpr ⟨_,quad_ok hp hr ht hP (units_ok e) h4⟩⟩⟩
  rw [total_congr 2 hm]
  exact kern_total h6 hp hT ht hcs hul hcl
    ((parent_congr hm).symm.trans (hst.trans (Nat.beq_eq.mp h3))) h hv

/-- Der Elternteil Nummer `i` der Liste. -/
def rowAt (i : ℕ) : Row := Witness.rows6.getD i ⟨[],0,[],false,[],0,0,0⟩

theorem rowAt_get {i : ℕ} (hi : i < Witness.rows6.length) : rowAt i = Witness.rows6[i] := by
  simp [rowAt,List.getD,hi]

/-- Der Elternteil Nummer `i` hat genau `v` Nachkommen. -/
def Counted (i v : ℕ) : Prop := ∀ s : Family 6 3,
  middleSpace s = rowSpan places_good6 (rowAt i) → parentTotal s 2 = v

theorem maps_refl {s t : Family d e} (h : middleSpace s = middleSpace t) :
    Nonempty (ParentMaps s t) := ⟨⟨1,by rw [movedSpace_one,h]⟩⟩

theorem sum_getD (vs : List ℕ) : ∑ i ∈ Finset.range vs.length, vs.getD i 0 = vs.sum := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.length_cons,Finset.sum_range_succ',List.sum_cons,add_comm,← ih]
    rfl

theorem profile632 (vs : List ℕ) (hl : vs.length = 1070)
    (h : ∀ i < 1070, Counted i (vs.getD i 0)) : profileCount [6,3,2] = vs.sum := by
  have hlen (i : Fin 1070) : i.val < Witness.rows6.length := lt_of_lt_of_eq i.isLt rows6_length.symm
  have hg (i : Fin 1070) : rowAt i.val ∈ Witness.rows6 := by
    rw [rowAt_get (hlen i)]
    exact List.getElem_mem _
  choose f hf _ _ using fun i : Fin 1070 => rows6_family _ (hg i)
  rw [profile_parents (by decide) (by decide) (by decide) (by decide) f ?_]
  · calc _ = ∑ i : Fin 1070, vs.getD i.val 0 :=
          Finset.sum_congr rfl fun i _ => h i.val i.isLt _ (hf i)
      _ = ∑ i ∈ Finset.range 1070, vs.getD i 0 := (Finset.sum_range (fun i => vs.getD i 0)).symm
      _ = _ := by rw [← sum_getD,hl]
  · intro A
    obtain ⟨R,⟨hR,P,hP⟩,hu⟩ := parents632 A
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hR
    let j : Fin 1070 := ⟨i,lt_of_lt_of_eq hi rows6_length⟩
    have hj : rowAt j.val = R := by rw [rowAt_get hi]; exact he
    refine ⟨j,⟨⟨P,by rw [hf,hj]; exact hP⟩⟩,?_⟩
    rintro l ⟨⟨Q,hQ⟩⟩
    have h1 : rowAt l.val = R := hu _ ⟨hg l,Q,by rw [← hf]; exact hQ⟩
    have h2 : Witness.rows6[l.val]'(hlen l) = Witness.rows6[i] := by
      rw [← rowAt_get (hlen l),h1,he]
    have hn := ascending_nodup rows6_ascending
    have h3 := (List.Nodup.getElem_inj_iff hn (i := l.val) (j := i)
      (hi := by rw [List.length_map]; exact hlen l) (hj := by rw [List.length_map]; exact hi)).mp
      (by rw [List.getElem_map,List.getElem_map,h2])
    exact Fin.ext h3

/-- Die Familie eines Listeneintrags nebst Stabilisatorordnung. -/
theorem counted_of {i v : ℕ} (hi : i < 1070)
    (h : ∀ s : Family 6 3, SolveRows places_good6 s (rowAt i).rs →
      Nat.card (parent s) = (rowAt i).stab → parentTotal s 2 = v) : Counted i v := by
  have hmem : rowAt i ∈ Witness.rows6 := by
    rw [rowAt_get (lt_of_lt_of_eq hi rows6_length.symm)]
    exact List.getElem_mem _
  obtain ⟨s,hs,_⟩ := checkRow_sound places_good6 (by decide)
    (List.all_eq_true.mp rows6_good _ hmem)
  have hsp : middleSpace s = rowSpan places_good6 (rowAt i) := rows_middle places_good6 hs
  have hst : Nat.card (parent s) = (rowAt i).stab := by
    rw [← rows6_stab _ hmem,← hsp]
    rfl
  intro t ht
  rw [total_congr 2 (maps_refl (ht.trans hsp.symm))]
  exact h s hs hst

#print axioms link_total
#print axioms profile632
#print axioms counted_of

end Gruppen2048.Binary.Third.Support
