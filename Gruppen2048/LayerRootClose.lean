module

public import Gruppen2048.LayerRootSegment

/-! A final comparison of the parent indices with the dimension filter. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root

open Third Third.Pairing Third.Wide Third.Witness Orb

variable {d e h k m n : ℕ} {L : List Row} {s : Fin L.length → Family d e}
    {a : Fin m → Frame d e h k} {b : Fin n → Frame d e h k}
    {xs ys : List (Fin L.length)}

def wanted (h : ℕ) : ℕ → List Row → List ℕ
  | _, [] => []
  | i, r::rs => if Nat.ble h r.dim then i :: wanted h (i+1) rs else wanted h (i+1) rs

theorem wanted_get (i : ℕ) (j : Fin L.length) (hj : h ≤ (L.get j).dim) :
    i + j.val ∈ wanted h i L := by
  induction L generalizing i with
  | nil => exact j.elim0
  | cons r rs ih =>
    induction j using Fin.cases with
    | zero =>
      have hh : Nat.ble h r.dim = true := Nat.ble_eq.mpr hj
      simp [wanted,hh]
    | succ j =>
      have he := ih (i+1) j hj
      rw [Fin.val_succ,show i + (j.val+1) = i+1+j.val by omega,wanted]
      split
      · exact List.mem_cons_of_mem _ he
      · exact he

theorem Bundle.merge (ha : Bundle s a xs) (hb : Bundle s b ys) (hp : Parents L s)
    (hn : Moment.ascending (order 24 ((xs ++ ys).map Fin.val)) = true) :
    Bundle s (Fin.append a b) (xs ++ ys) :=
  ha.join hb hp (List.Nodup.of_map Fin.val
    ((order_perm 24 _).nodup_iff.mp (Moment.ascending_nodup hn)))

theorem Bundle.complete (ha : Bundle s a xs) (hp : Parents L s)
    (hv : sameList (order 24 (xs.map Fin.val)) (wanted h 0 L) = true) : All a := by
  apply hp.complete
  intro i hi
  apply ha.over
  have hm := wanted_get 0 i hi
  rw [zero_add,← sameList_eq hv,(order_perm 24 _).mem_iff] at hm
  obtain ⟨j,hj,he⟩ := List.mem_map.mp hm
  exact (Fin.ext he : j = i) ▸ hj

#print axioms Bundle.merge
#print axioms Bundle.complete

end Gruppen2048.Binary.Fourth.Layer.Root
