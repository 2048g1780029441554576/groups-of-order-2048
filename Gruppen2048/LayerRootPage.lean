module

public import Gruppen2048.LayerRootParents

/-! Join consecutive ranges of the parent invariant before counting orbits. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root

open Third Third.Pairing Third.Wide Third.Witness Third.Moment Third.Small.Cover

variable {d n e i j k : ℕ} {ps : Places} {hp : GoodPlaces d n ps}

structure Page (hp : GoodPlaces d n ps) (e i j : ℕ) where
  L : List Row
  s : Fin L.length → Family d e
  rows : ∀ t, SolveRows hp (s t) (L.get t).rs
  checked : L.all (checkRow d n e (tables d ps)) = true
  sep : L.Pairwise fun a b => apart d ps a b = true
  bounds : ∀ x ∈ L, i ≤ Third.Small.Cover.key x ∧ Third.Small.Cover.key x < j
  le : i ≤ j

def Page.join (x : Page hp e i j) (y : Page hp e j k) : Page hp e i k where
  L := x.L ++ y.L
  s := fun t => Fin.append x.s y.s (Fin.cast (List.length_append ..) t)
  rows := by
    intro t
    let u := Fin.cast (List.length_append ..) t
    have hu : t = Fin.cast (List.length_append ..).symm u := rfl
    rw [hu]
    simp only [Fin.cast_cast,Fin.cast_refl,id_eq]
    induction u using Fin.addCases with
    | left z =>
      rw [Fin.append_left]
      have he : (x.L ++ y.L).get (Fin.cast (List.length_append ..).symm (z.castAdd y.L.length))
          = x.L.get z := List.getElem_append_left z.isLt
      rw [he]
      exact x.rows z
    | right z =>
      rw [Fin.append_right]
      have he : (x.L ++ y.L).get (Fin.cast (List.length_append ..).symm (z.natAdd x.L.length))
          = y.L.get z := by
        simp only [List.get_eq_getElem,Fin.val_cast,Fin.val_natAdd]
        rw [List.getElem_append_right (by omega)]
        simp
      rw [he]
      exact y.rows z
  checked := by simp [List.all_append,x.checked,y.checked]
  sep := by
    refine List.pairwise_append.mpr ⟨x.sep,y.sep,?_⟩
    intro a ha b hb
    have hn := ne_of_lt (lt_of_lt_of_le (x.bounds a ha).2 (y.bounds b hb).1)
    have hh : Nat.beq (Small.Cover.key a) (Small.Cover.key b) = false :=
      Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp hn)
    simp [apart,hh]
  bounds := by
    intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact ⟨(x.bounds a h).1,(x.bounds a h).2.trans_le y.le⟩
    · exact ⟨x.le.trans (y.bounds a h).1,(y.bounds a h).2⟩
  le := x.le.trans y.le

theorem Page.result (p : Page hp e i j) (he : e ≤ n) (hd : d ≤ 6)
    (hm : frames n e / frames e e ≤ (p.L.map (Small.Cover.mass d)).sum) : Parents p.L p.s :=
  parents hp he hd p.L p.s p.rows p.checked p.sep hm

#print axioms Page.join
#print axioms Page.result

end Gruppen2048.Binary.Fourth.Layer.Root
