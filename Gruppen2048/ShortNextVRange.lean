module

public import Gruppen2048.PcSquareApart
public import Gruppen2048.ShortNextJoin
public import Gruppen2048.ShortNextVPivots
public import Gruppen2048.ShortNextVTrees

set_option Elab.async false

@[expose] public section
namespace Gruppen2048.PC.ShortNextV
open Mark TwoTwoThree Mark.Slope
set_option maxHeartbeats 320000000
set_option maxRecDepth 65536

def part (r a n : ℕ) : List (List ℕ) :=
  if r = 0 then singleBases (List.range' a n)
  else ((List.range' a n).filter (fun x => decide (x < (x ^^^ r)))).map (fun x => [x,r])

def Goal (r a n : ℕ) (dst : List (List ℕ)) : Prop :=
  FlagTargets shortElem5 (part r a n) dst

theorem join {r a b n m : ℕ} {dst : List (List ℕ)} (h : Goal r a n dst)
    (h' : Goal r (a+n) m dst) (he : n+m = b) : Goal r a b dst := by
  subst b
  have e : part r a (n+m) = part r a n ++ part r (a+n) m := by
    unfold part singleBases
    rw [← List.range'_append_1]
    split <;> simp only [List.filter_append, List.map_append]
  unfold Goal
  rw [e]
  intro p k G _ bs hb hh
  exact FlagTargets.append h h' hb hh

theorem band {r a n : ℕ} {z : BasisTree} {dst : List (List ℕ)} {us : List Journey.Ticket}
    (ht : z.rows = dst) (hw : Journey.check z rides5 (part r a n) us = true) :
    Goal r a n dst := by
  subst dst
  intro p k G _ bs hb hh
  exact Journey.sound shortElem5_bounded good5 rides5_ok hw hb hh

private theorem limit {vs : List ℕ} (h : ∀ a ∈ vs, a < 2 ^ 15) :
    ∀ a ∈ combos vs, a < 2 ^ 15 := by
  induction vs with
  | nil => simp [combos]
  | cons a vs ih =>
    have ht := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    intro x hx
    rw [combos_cons_eq_append] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ht x hx
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact Nat.xor_lt_two_pow (h a List.mem_cons_self) (ht y hy)

private theorem allIn : opts5 ⊆ List.range' 1 32767 := by
  intro x hx
  obtain ⟨ha,hb⟩ := List.mem_filter.mp hx
  have h : x < 32768 := limit (by decide +kernel) x ha
  have hn : x ≠ 0 := by
    rintro rfl
    simp at hb
  exact List.mem_range'_1.mpr (by omega)

private theorem withTail (xs ys : List ℕ) : combos xs ⊆ combos (xs ++ ys) := by
  induction xs with
  | nil =>
    obtain ⟨zs,hz⟩ := exists_combos_eq_zero_cons ys
    simp [combos,hz]
  | cons a xs ih =>
    rw [List.cons_append, combos_cons_eq_append, combos_cons_eq_append]
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact List.mem_append_left _ (ih hv)
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
      exact List.mem_append_right _ (List.mem_map.mpr ⟨x,ih hx,rfl⟩)

theorem starts_good : ∀ bs ∈ starts, GoodBasis 1 opts5 bs := by
  let small : List ℕ := (combos [1, 2, 4, 8, 16, 32, 64, 128, 256, 512]).filter (fun x => x &&& 32767 != 0)
  have hc : starts ⊆ singleBases small := by decide +kernel
  intro bs hb
  apply single_good
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (hc hb)
  obtain ⟨hx,hp⟩ := List.mem_filter.mp hx
  exact List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨withTail _ [1024,2048,4096,8192,16384] hx,hp⟩,rfl⟩

theorem firstCover (h : Goal 0 1 32767 starts) : FlagCoverAt [5] 2 shortElem5 starts := by
  have ha : FlagCoverAt [5] 2 shortElem5 (singleBases opts5) :=
    FlagCoverAt.fromBasisCover (singleBases_cover _) viable5 (fun _ hb => single_good hb)
      (by decide) (by decide) shortReady5
  apply ha.mapTargets
  intro p k G _ bs hb hh
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
  exact h (List.mem_map.mpr ⟨x,allIn hx,rfl⟩) hh

theorem reaches {r : ℕ} (hr : r ≠ 0) (h : Goal r 1 32767 bases7) :
    FlagTargets shortElem5 (growFlag opts5 [r]) bases7 := by
  intro p k G _ bs hb hh
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
  obtain ⟨hx,hg⟩ := List.mem_filter.mp hx
  have he : x < x ^^^ r := by
    have := List.all_eq_true.mp hg r (by simp [combos])
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp this).1
  apply h _ hh
  rw [part, ite_eq_right hr]
  exact List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨allIn hx,decide_eq_true he⟩,rfl⟩

#print axioms firstCover
#print axioms starts_good
#print axioms reaches

end Gruppen2048.PC.ShortNextV
