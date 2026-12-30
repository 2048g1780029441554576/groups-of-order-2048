module

public import Gruppen2048.Feasible
public import Gruppen2048.Result

/-!
Rechnung für den Schlusssatz mit einer beliebigen Liste offener Profile:
Weicht die Zählung nur dort von der Tabelle ab, so ist die Gesamtzahl der Sollwert
plus die Abweichungen der offenen Profile.
-/

@[expose] public section

namespace Gruppen2048

theorem swap_open {f g : Shape → ℕ} {o l : List Shape} (hs : o.Sublist l) (hn : l.Nodup)
    (h : ∀ p ∈ l, p ∉ o → f p = g p) :
    (l.map f).sum + (o.map g).sum = (l.map g).sum + (o.map f).sum := by
  induction hs with
  | slnil => rfl
  | @cons o l a hs ih =>
    have hn' := List.nodup_cons.mp hn
    have h1 := h a List.mem_cons_self fun hm => hn'.1 (hs.subset hm)
    have h2 := ih hn'.2 fun p hp => h p (List.mem_cons_of_mem _ hp)
    simp only [List.map_cons,List.sum_cons]
    omega
  | @cons_cons o l a hs ih =>
    have hn' := List.nodup_cons.mp hn
    have h2 := ih hn'.2 fun p hp hq => h p (List.mem_cons_of_mem _ hp) fun hm => by
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hn'.1 hp
      · exact hq hm
    simp only [List.map_cons,List.sum_cons]
    omega

theorem class_open {c n : ℕ} (hc : c < 11) {rs : Table} {o : List Shape}
    (hv : ((candidates c).map (predicted · rs)).sum = n) (hs : o.Sublist (candidates c))
    (h : ∀ p ∈ candidates c, p ∉ o → profileCount p = predicted p rs) :
    classCount c + (o.map (predicted · rs)).sum = n + (o.map profileCount).sum := by
  rw [sum_over_candidates c hc,← hv]
  exact swap_open hs (candidates_nodup c) h

def rowsOf : ℕ → Table
  | 2 => rows2
  | 3 => rows3
  | 4 => rows4
  | 5 => rows5
  | 6 => rows6
  | 7 => rows7
  | 8 => rows8
  | 9 => rows9
  | 10 => rows10
  | _ => []

def classTotals : List ℕ := [1774274116992170,5754354301338,963115171,6773234,359997,11521,1098,40,5]

set_option maxRecDepth 100000 in
theorem candidate_totals : [2,3,4,5,6,7,8,9,10].map
    (fun c => ((candidates c).map (predicted · (rowsOf c))).sum) = classTotals := by
  decide +kernel

/-- Die unbedingte Bilanz: Gesamtzahl plus Sollwerte der offenen Profile ist
Sollsumme plus deren wahre Anzahlen. -/
theorem balance (o : ℕ → List Shape) (hs : ∀ c, 2 ≤ c → c ≤ 10 → (o c).Sublist (candidates c))
    (h : ∀ c, 2 ≤ c → c ≤ 10 → ∀ p ∈ candidates c, p ∉ o c →
      profileCount p = predicted p (rowsOf c)) :
    numberOfGroups 2048 +
      ([2,3,4,5,6,7,8,9,10].map fun c => ((o c).map (predicted · (rowsOf c))).sum).sum =
    1780029441554576 +
      ([2,3,4,5,6,7,8,9,10].map fun c => ((o c).map profileCount).sum).sum := by
  have ht := candidate_totals
  simp only [classTotals,List.map_cons,List.map_nil,List.cons.injEq,and_true] at ht
  obtain ⟨t2,t3,t4,t5,t6,t7,t8,t9,t10⟩ := ht
  have k (c : ℕ) (hl : 2 ≤ c) (hu : c ≤ 10) {n : ℕ}
      (hv : ((candidates c).map (predicted · (rowsOf c))).sum = n) :=
    class_open (by omega) hv (hs c hl hu) (h c hl hu)
  have k2 := k 2 (by decide) (by decide) t2
  have k3 := k 3 (by decide) (by decide) t3
  have k4 := k 4 (by decide) (by decide) t4
  have k5 := k 5 (by decide) (by decide) t5
  have k6 := k 6 (by decide) (by decide) t6
  have k7 := k 7 (by decide) (by decide) t7
  have k8 := k 8 (by decide) (by decide) t8
  have k9 := k 9 (by decide) (by decide) t9
  have k10 := k 10 (by decide) (by decide) t10
  rw [partition_classes]
  simp only [classes,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,count_one,count_eleven]
  omega

end Gruppen2048
