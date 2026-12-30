module

public import Gruppen2048.PcSpaceAxis

/-!
# Der Kern der Projektion entlang der ganzen Ebene

Der Kern von `dropTwo e` besteht aus dem Nullvektor und genau den drei
Achsenpunkten. Der Kern jeder einzelnen Achsenprojektion besteht aus dem
Nullvektor und dem zugehörigen Achsenpunkt. Ein Unterraum enthält daher einen
solchen Kern genau dann, wenn er den Achsenpunkt enthält.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

/-- Über dem Zweierkörper gibt es nur zwei Werte. -/
private theorem planeKernel_bit (a : F) : a = 0 ∨ a = 1 := by
  have hz : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  exact hz a

/-- Die Projektion `dropTwo` verschiebt die Koordinaten um zwei Stellen. -/
private theorem planeKernel_apply {e : ℕ} (x : Vec (e+2)) (i : Fin e) :
    dropTwo e x i = x i.succ.succ := by
  first
    | rfl
    | simp [dropTwo]

/-- Vektoren im Kern von `dropTwo` verschwinden ab der dritten Stelle. -/
private theorem planeKernel_tail {e : ℕ} {x : Vec (e+2)}
    (hx : x ∈ (dropTwo e).ker) (i : Fin e) : x i.succ.succ = 0 := by
  have h : dropTwo e x i = 0 := congrFun (LinearMap.mem_ker.mp hx) i
  rw [planeKernel_apply] at h
  exact h

/-- Vektoren im Kern von `dropTwo` sind durch ihre ersten beiden
Koordinaten bestimmt. -/
private theorem planeKernel_ext {e : ℕ} {x y : Vec (e+2)}
    (hx : x ∈ (dropTwo e).ker) (hy : y ∈ (dropTwo e).ker)
    (h0 : x 0 = y 0) (h1 : x (Fin.succ 0) = y (Fin.succ 0)) : x = y := by
  funext i
  cases i using Fin.cases with
  | zero => exact h0
  | succ j =>
    cases j using Fin.cases with
    | zero => exact h1
    | succ k => exact (planeKernel_tail hx k).trans (planeKernel_tail hy k).symm

/-- Der Kern jeder Achsenprojektion liegt im Kern von `dropTwo`. -/
private theorem planeKernel_of_project {e : ℕ} (s : Axis) {x : Vec (e+2)}
    (h : x ∈ (s.project e).ker) : x ∈ (dropTwo e).ker := by
  rw [LinearMap.mem_ker]
  funext i
  have hi : s.project e x i.succ = 0 := congrFun (LinearMap.mem_ker.mp h) i.succ
  rw [Axis.project_succ] at hi
  exact (planeKernel_apply x i).trans hi

/-- Die ersten beiden Koordinaten des ersten Achsenpunktes. -/
private theorem planeKernel_first (e : ℕ) :
    (Axis.first.point e) 0 = 1 ∧ (Axis.first.point e) (Fin.succ 0) = 0 := by
  rw [Axis.point_first]
  exact ⟨unit_first_zero (e+1), unit_first_succ (0 : Fin (e+1))⟩

/-- Die ersten beiden Koordinaten des zweiten Achsenpunktes. -/
private theorem planeKernel_second (e : ℕ) :
    (Axis.second.point e) 0 = 0 ∧ (Axis.second.point e) (Fin.succ 0) = 1 := by
  rw [Axis.point_second]
  constructor
  · change (if (Fin.succ 0 : Fin (e+2)) = 0 then (1 : F) else 0) = 0
    exact if_neg (Fin.succ_ne_zero _)
  · change (if (Fin.succ 0 : Fin (e+2)) = Fin.succ 0 then (1 : F) else 0) = 1
    exact if_pos rfl

/-- Die ersten beiden Koordinaten des dritten Achsenpunktes. -/
private theorem planeKernel_both (e : ℕ) :
    (Axis.both.point e) 0 = 1 ∧ (Axis.both.point e) (Fin.succ 0) = 1 := by
  obtain ⟨a0, a1⟩ := planeKernel_first e
  obtain ⟨b0, b1⟩ := planeKernel_second e
  rw [Axis.point_both]
  constructor
  · change (Axis.first.point e) 0 + (Axis.second.point e) 0 = 1
    rw [a0, b0, add_zero]
  · change (Axis.first.point e) (Fin.succ 0) + (Axis.second.point e) (Fin.succ 0) = 1
    rw [a1, b1, zero_add]

/-- Jeder Achsenpunkt liegt im Kern der Projektion entlang der Ebene. -/
theorem Axis.point_mem_plane (s : Axis) (e : ℕ) : s.point e ∈ (dropTwo e).ker :=
  planeKernel_of_project s (s.point_mem e)

/-- Jeder von null verschiedene Vektor im Kern von `dropTwo` ist ein
Achsenpunkt. -/
theorem Axis.plane_cases {e : ℕ} (x : Vec (e+2)) (hx : x ∈ (dropTwo e).ker) (hne : x ≠ 0) :
    ∃ s : Axis, s.point e = x := by
  rcases planeKernel_bit (x 0) with h0 | h0
  · rcases planeKernel_bit (x (Fin.succ 0)) with h1 | h1
    · exact (hne (planeKernel_ext hx (Submodule.zero_mem _) h0 h1)).elim
    · exact ⟨Axis.second, planeKernel_ext (Axis.point_mem_plane _ e) hx
        ((planeKernel_second e).1.trans h0.symm)
        ((planeKernel_second e).2.trans h1.symm)⟩
  · rcases planeKernel_bit (x (Fin.succ 0)) with h1 | h1
    · exact ⟨Axis.first, planeKernel_ext (Axis.point_mem_plane _ e) hx
        ((planeKernel_first e).1.trans h0.symm)
        ((planeKernel_first e).2.trans h1.symm)⟩
    · exact ⟨Axis.both, planeKernel_ext (Axis.point_mem_plane _ e) hx
        ((planeKernel_both e).1.trans h0.symm)
        ((planeKernel_both e).2.trans h1.symm)⟩

/-- Der Kern einer Achsenprojektion besteht aus dem Nullvektor und dem
zugehörigen Achsenpunkt. -/
theorem Axis.project_ker {e : ℕ} (s : Axis) (x : Vec (e+2)) :
    x ∈ (s.project e).ker ↔ x = 0 ∨ x = s.point e := by
  constructor
  · intro h
    have hp : x ∈ (dropTwo e).ker := planeKernel_of_project s h
    have hz : s.project e x 0 = 0 := congrFun (LinearMap.mem_ker.mp h) 0
    rw [Axis.project_zero] at hz
    rcases s with _ | _ | _
    · -- Erste Achse: die zweite Koordinate verschwindet.
      have h1 : x (Fin.succ 0) = 0 := hz
      rcases planeKernel_bit (x 0) with h0 | h0
      · left
        exact planeKernel_ext hp (Submodule.zero_mem _) h0 h1
      · right
        exact planeKernel_ext hp (Axis.point_mem_plane _ e)
          (h0.trans (planeKernel_first e).1.symm)
          (h1.trans (planeKernel_first e).2.symm)
    · -- Zweite Achse: die erste Koordinate verschwindet.
      have h0 : x 0 = 0 := hz
      rcases planeKernel_bit (x (Fin.succ 0)) with h1 | h1
      · left
        exact planeKernel_ext hp (Submodule.zero_mem _) h0 h1
      · right
        exact planeKernel_ext hp (Axis.point_mem_plane _ e)
          (h0.trans (planeKernel_second e).1.symm)
          (h1.trans (planeKernel_second e).2.symm)
    · -- Dritte Achse: beide Koordinaten stimmen überein.
      have hs : x 0 + x (Fin.succ 0) = 0 := hz
      rcases planeKernel_bit (x 0) with h0 | h0
      · rcases planeKernel_bit (x (Fin.succ 0)) with h1 | h1
        · left
          exact planeKernel_ext hp (Submodule.zero_mem _) h0 h1
        · rw [h0, h1, zero_add] at hs
          exact ((one_ne_zero : (1 : F) ≠ 0) hs).elim
      · rcases planeKernel_bit (x (Fin.succ 0)) with h1 | h1
        · rw [h0, h1, add_zero] at hs
          exact ((one_ne_zero : (1 : F) ≠ 0) hs).elim
        · right
          exact planeKernel_ext hp (Axis.point_mem_plane _ e)
            (h0.trans (planeKernel_both e).1.symm)
            (h1.trans (planeKernel_both e).2.symm)
  · intro h
    rcases h with h | h
    · rw [h]
      exact Submodule.zero_mem _
    · rw [h]
      exact s.point_mem e

/-- Ein Unterraum enthält den Kern einer Achsenprojektion genau dann, wenn er
den zugehörigen Achsenpunkt enthält. -/
theorem Axis.ker_le {e : ℕ} (s : Axis) (U : Plane (e+2)) :
    (s.project e).ker ≤ U ↔ s.point e ∈ U := by
  constructor
  · intro h
    exact h (s.point_mem e)
  · intro h x hx
    rcases (Axis.project_ker s x).mp hx with h0 | h0
    · rw [h0]
      exact Submodule.zero_mem U
    · rw [h0]
      exact h

end Gruppen2048.Binary.Space
