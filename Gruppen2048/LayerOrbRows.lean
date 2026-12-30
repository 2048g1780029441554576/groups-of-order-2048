module

public import Gruppen2048.LayerOrbPattern
public import Gruppen2048.LayerOrbSheet

/-! Jeder Fixpunktnachweis darf seinen eigenen Start wählen. Damit
bleiben nur einzelne Zeilen, unabhängig von der Wahl der Koordinaten
für die anderen Zeilen derselben Faser. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Orb

open Third

variable {d e h k : ℕ} {us : List Eval.Block}
    (a : Fin us.length → Frame d e h k)

def Rows (g : ∀ i, Grouping (a i) (us.get i)) :=
  ∀ i j, ∃ o : Start (a i).2, o.Explains ((g i).rep j) ((us.get i).entries.get j).code

theorem verify_rows (hs : d+e+h+k = 11) (hd : 0 < d) (he : 0 < e) (hh : 0 < h)
    (hk : 0 < k) {N : ℕ} (hj : Separate a)
    (ha : ∀ p : Fourth.Label d e h k, ∃ i P, Link (base p) (a i) P)
    (g : ∀ i, Grouping (a i) (us.get i)) (codes : Rows (us := us) a g)
    (ht : Eval.checked us = true ∧ Eval.total us = N) :
    profileCount [d,e,h,k] = N := by
  rw [profile_realized hs hd he hh hk a hj ha,← ht.2,Eval.total,list_sum_fin]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hu := List.all_eq_true.mp ht.1 _ (List.get_mem us i)
  apply grouped _ _ (g i) hu
  intro j
  simp only [Eval.Block.check,Bool.and_eq_true,List.all_eq_true] at hu
  have hc := hu.1.1.1 _ (List.get_mem (us.get i).entries j)
  obtain ⟨o,ho⟩ := codes i j
  exact o.explained_fixed _ (Bool.and_eq_true_iff.mp hc).1 ho

#print axioms verify_rows

end Gruppen2048.Binary.Fourth.Layer.Orb
