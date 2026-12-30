module

public import Gruppen2048.CubicWideMinimalEntry

/-! Conclusions exported by a verified table: unique coverage of all
minimal supports and exact orders and plane counts for its parents. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Minimal

open Pairing Support Witness Moment

variable {d r m : ℕ} {ps : Places}

def Verified (hp : GoodPlaces d m ps) (r : ℕ) (L : List Entry) : Prop :=
  ∃ s : Fin L.length → Family d r,
    (∀ i, SolveRows hp (s i) (L.get i).row.rs ∧
      Nat.card (parent (s i)) = (L.get i).row.stab ∧
      Nat.card (MinimalPlanes (s i) 2) = (L.get i).count) ∧
    ∀ a : Root d r 2, ∃! i, Nonempty (ToRows (s i) a.val.E)

def Distinct (hp : GoodPlaces d m ps) (L : List Entry) : Prop :=
  ∀ i j : Fin L.length, (L.get i).row.sig = (L.get j).row.sig →
    ∀ P : First d, movedSpace P (rowSpan hp (L.get i).row) = rowSpan hp (L.get j).row → i = j

theorem distinct_of_ascending (hp : GoodPlaces d m ps) {L : List Entry}
    (ha : ascending (L.map fun x => x.row.sig) = true) : Distinct hp L := by
  intro i j he _ _
  have hn := ascending_nodup ha
  have hi : i.val < (L.map fun x => x.row.sig).length := by simp
  have hj : j.val < (L.map fun x => x.row.sig).length := by simp
  refine Fin.ext ((hn.getElem_inj_iff (hi := hi) (hj := hj)).mp ?_)
  rw [List.getElem_map,List.getElem_map]
  exact he

theorem verified (hp : GoodPlaces d m ps) (hd : d ≤ 6) {L : List Entry}
    (hv : L.all (Entry.valid d r m ps (tables d ps)) = true)
    (ha : Distinct hp L)
    (hm : Nat.card (Root d r 2) = (L.map (Entry.mass d)).sum) :
    Verified hp r L := by
  classical
  have he (i : Fin L.length) :=
    Entry.sound hp hd (List.all_eq_true.mp hv _ (List.get_mem L i))
  choose s hs hb hc hn hp0 ho using he
  let c (i : Fin L.length) := (L.get i).orbit d
  let n (i : Fin L.length) := (L.get i).count
  have hpos (i : Fin L.length) : 0 < c i := by
    have hg : 0 < frames d d := by rw [← basis_count]; exact Nat.card_pos
    exact (Nat.pos_of_mul_pos_right ((ho i).symm ▸ hg : 0 < (L.get i).orbit d * (L.get i).row.stab))
  have H : SupportList 2 s c n := by
    constructor
    · intro i j P hP
      refine ha i j ((hc i).symm.trans ((cubes_eq P hP).trans (hc j))) P ?_
      rw [← show middleSpace (s i) = rowSpan hp (L.get i).row from rows_middle _ (hs i),
        ← show middleSpace (s j) = rowSpan hp (L.get j).row from rows_middle _ (hs j)]
      exact hP
    · exact fun i => (Nat.mul_le_mul_left _ (hb i)).trans_eq (ho i)
    · exact hn
    · exact fun i => ⟨hpos i,hp0 i⟩
    · rw [hm,← Fin.sum_univ_getElem]
      refine le_of_eq (Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun i => ?_)
      rw [List.getElem_map,Entry.mass,framesCalc_eq]
      rfl
  refine ⟨s,fun i => ⟨hs i,?_,H.count i⟩,H.cover⟩
  exact Nat.eq_of_mul_eq_mul_left (hpos i) ((H.order i).trans (ho i).symm)

#print axioms verified

end Gruppen2048.Binary.Third.Wide.Minimal
