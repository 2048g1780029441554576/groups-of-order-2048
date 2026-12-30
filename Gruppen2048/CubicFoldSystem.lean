module

public import Gruppen2048.CubicFoldTests
public import Gruppen2048.CubicFoldShift
public import Gruppen2048.CubicFoldSupportRows
public import Gruppen2048.CubicFoldRestrict

/-! Die Bedingungen der Zählformel als lineares System in den
quadratischen Koeffizienten. Man benötigt nur geordnete Tripel
verschiedener Indizes und alle geordneten Paare. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

variable {d : ℕ}

def square (a : ArrayQ d) (i : Fin d) : Target d := a ⟨(i,i),le_rfl⟩

def mixed (a : ArrayQ d) (i j : Fin d) : Target d :=
  if h : i < j then a ⟨(i,j),h.le⟩
  else if g : j < i then a ⟨(j,i),g.le⟩ else 0

def pairEq (a : ArrayQ d) (i j : Fin d) : F :=
  (mixed a i j).2 + ((mixed a i j).1 (unit i) + (square a i).1 (unit j))

def tripleEq (a : ArrayQ d) (i j k : Fin d) : F :=
  (mixed a i j).1 (unit k) + ((mixed a i k).1 (unit j) + (mixed a j k).1 (unit i))

theorem mixed_comm (a : ArrayQ d) (i j : Fin d) : mixed a i j = mixed a j i := by
  rcases lt_trichotomy i j with h|rfl|h
  · simp [mixed,h,not_lt.mpr h.le]
  · rfl
  · simp [mixed,h,not_lt.mpr h.le]

theorem square_eq (a : ArrayQ d) (i : Fin d) : expand a (unit i) = square a i := by
  have he := congrFun (extract_expand a) (⟨(i,i),le_rfl⟩ : Pair d)
  simpa only [extract,ite_true,square] using he

theorem mixed_lt (a : ArrayQ d) (i j : Fin d) (h : i < j) :
    tensorPol (expand a) (unit i) (unit j) = mixed a i j := by
  have he := congrFun (extract_expand a) (⟨(i,j),h.le⟩ : Pair d)
  simpa only [extract,h.ne,ite_false,mixed,dite_eq_left h] using he

theorem mixed_eq (a : ArrayQ d) (i j : Fin d) :
    tensorPol (expand a) (unit i) (unit j) = mixed a i j := by
  rcases lt_trichotomy i j with h|rfl|h
  · exact mixed_lt a i j h
  · rw [tensorPol,sub_sub,twice,vector_add_self,sub_zero]
    simp [mixed,expand]
  · rw [testPol_comm,mixed_comm a i j]
    exact mixed_lt a j i h

theorem triple_swap (a : ArrayQ d) (i j k : Fin d) :
    tripleEq a i j k = tripleEq a j i k := by
  unfold tripleEq
  rw [mixed_comm a i j,add_comm ((mixed a i k).1 (unit j))]

theorem triple_tail (a : ArrayQ d) (i j k : Fin d) :
    tripleEq a i j k = tripleEq a i k j := by
  unfold tripleEq
  rw [mixed_comm a j k,add_left_comm]

theorem triple_diag (a : ArrayQ d) (i j : Fin d) : tripleEq a i i j = 0 := by
  rw [tripleEq,vector_add_self,add_zero]
  simp [mixed]

theorem triple_full (a : ArrayQ d)
    (h : ∀ i j k, i < j → j < k → tripleEq a i j k = 0) (i j k : Fin d) :
    tripleEq a i j k = 0 := by
  have sort2 (u v w : Fin d) (hu : u ≤ v) (hw : u ≤ w) :
      tripleEq a u v w = 0 := by
    rcases hu.eq_or_lt with rfl|ha
    · exact triple_diag a _ _
    rcases hw.eq_or_lt with rfl|hb
    · rw [triple_tail,triple_diag]
    rcases lt_trichotomy v w with hc|rfl|hc
    · exact h _ _ _ ha hc
    · rw [triple_swap,triple_tail,triple_diag]
    · rw [triple_tail]
      exact h _ _ _ hb hc
  by_cases hi : i ≤ j ∧ i ≤ k
  · exact sort2 _ _ _ hi.1 hi.2
  by_cases hj : j ≤ i ∧ j ≤ k
  · rw [triple_swap]
    exact sort2 _ _ _ hj.1 hj.2
  rw [triple_tail,triple_swap]
  exact sort2 _ _ _ (by omega) (by omega)

theorem law_system (a : ArrayQ d) :
    tensorLaw (expand a) ↔ (∀ i j, pairEq a i j = 0) ∧
      ∀ i j k, i < j → j < k → tripleEq a i j k = 0 := by
  rw [tests_iff _ (expand_inside a)]
  simp only [test,three,mixed_eq,square_eq,pairEq,tripleEq]
  exact and_congr_right fun _ => ⟨fun h i j k _ _ => h i j k,triple_full a⟩

def equations (P : First d) (L : Submodule F (Target d)) (a : ArrayQ d) : Prop :=
  ((∀ i j, pairEq a i j = 0) ∧ ∀ i j k, i < j → j < k → tripleEq a i j k = 0) ∧
    shiftedArray P a = a ∧ ∀ p, a p ∈ L

theorem equations_iff (P : First d) (L : Submodule F (Target d)) (a : ArrayQ d) :
    equations P L a ↔ expand a ∈ family P L := by
  rw [equations,mem_family,law_system,shifted_iff,span_expand_le]
  exact and_congr_right fun _ => (and_iff_right (expand_inside a)).symm

def solutions (P : First d) (L : Submodule F (Target d)) :=
  (family P L).comap (expansion d)

theorem mem_solutions (P : First d) (L : Submodule F (Target d)) (a : ArrayQ d) :
    a ∈ solutions P L ↔ equations P L a := (equations_iff P L a).symm

def solutionMap (P : First d) (L : Submodule F (Target d)) :
    solutions P L →ₗ[F] family P L :=
  ((expansion d).domRestrict (solutions P L)).codRestrict (family P L) (fun a => a.property)

theorem solution_bijective (P : First d) (L : Submodule F (Target d)) :
    Function.Bijective (solutionMap P L) := by
  constructor
  · intro a b h
    exact Subtype.ext (expand_injective (congrArg Subtype.val h))
  · intro t
    have he := expand_extract t.val t.property.2.1
    have h : extract t.val ∈ solutions P L := by
      change expand (extract t.val) ∈ family P L
      rw [he]
      exact t.property
    exact ⟨⟨_,h⟩,Subtype.ext he⟩

theorem solutions_rank (P : First d) (L : Submodule F (Target d)) :
    Module.finrank F (solutions P L) = Module.finrank F (family P L) :=
  (LinearEquiv.ofBijective (solutionMap P L) (solution_bijective P L)).finrank_eq

end Gruppen2048.Binary.Third.Pairing.Fold
