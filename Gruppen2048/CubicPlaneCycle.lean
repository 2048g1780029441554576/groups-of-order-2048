module

public import Gruppen2048.CubicPlaneChanges

/-!
# Lineare Abbildungen auf einer Ebene über dem Primkörper

Eine invertierbare lineare Abbildung, die eine Ebene mit den drei von null
verschiedenen Vektoren `l`, `g`, `l + g` festhält, permutiert diese drei
Vektoren. Es gibt genau sechs Möglichkeiten. Gilt `T (T v) = v + T v` für ein
`v ≠ 0`, so ist die Permutation ein Dreierzyklus, und nur die Null bleibt fest.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d : ℕ}

/-- Die Abbildung `T` bildet beide Erzeuger in ihr gemeinsames Erzeugnis ab. -/
def planeStable (T : Covec d ≃ₗ[F] Covec d) (l g : Covec d) : Prop :=
  T l ∈ Submodule.span F ({l,g} : Set (Covec d)) ∧
    T g ∈ Submodule.span F ({l,g} : Set (Covec d))

/-- Jede Linearform ist zu sich selbst entgegengesetzt. -/
theorem planeCycle_twice (m : Covec d) : m + m = 0 := by
  have h : ((1 : F) + 1) • m = 0 := by
    rw [mixed_twice, zero_smul]
  rwa [add_smul, one_smul] at h

/-- Eine invertierbare Abbildung annulliert nur die Null. -/
theorem planeCycle_zero (T : Covec d ≃ₗ[F] Covec d) {m : Covec d}
    (h : T m = 0) : m = 0 :=
  T.injective (h.trans (map_zero T).symm)

/-- Die Summe beider Erzeuger liegt im Erzeugnis. -/
theorem planeCycle_mem_add (l g : Covec d) :
    l + g ∈ Submodule.span F ({l,g} : Set (Covec d)) :=
  Submodule.add_mem _ (planeBasis_mem_left l g) (planeBasis_mem_right l g)

/-- Bei einer stabilen Ebene bleibt jedes Element unter `T` in der Ebene. -/
theorem planeStable_mem (T : Covec d ≃ₗ[F] Covec d) (l g : Covec d)
    (hs : planeStable T l g) (m : Covec d)
    (hm : m ∈ Submodule.span F ({l,g} : Set (Covec d))) :
    T m ∈ Submodule.span F ({l,g} : Set (Covec d)) := by
  obtain ⟨h1, h2⟩ := hs
  rcases planeChange_cases l g m hm with h | h | h | h
  · rw [h, map_zero]
    exact Submodule.zero_mem _
  · rw [h]
    exact h1
  · rw [h]
    exact h2
  · rw [h, map_add]
    exact Submodule.add_mem _ h1 h2

/-- Die Ebene ist genau dann stabil, wenn `T` auf den drei von null
verschiedenen Vektoren als eine der sechs Permutationen wirkt. -/
theorem planeStable_iff (T : Covec d ≃ₗ[F] Covec d) (l g : Covec d)
    (hl : l ≠ 0) (hg : g ≠ 0) (hlg : l ≠ g) :
    planeStable T l g ↔
      (T l = l ∧ T g = g) ∨ (T l = l ∧ T g = l+g) ∨
      (T l = l+g ∧ T g = g) ∨ (T l = g ∧ T g = l) ∨
      (T l = g ∧ T g = l+g) ∨ (T l = l+g ∧ T g = l) := by
  unfold planeStable
  constructor
  · rintro ⟨h1, h2⟩
    have hTl : T l ≠ 0 := fun h => hl (planeCycle_zero T h)
    have hTg : T g ≠ 0 := fun h => hg (planeCycle_zero T h)
    have hT : T l ≠ T g := fun h => hlg (T.injective h)
    rcases planeChange_cases l g (T l) h1 with hx | hx | hx | hx
    · exact absurd hx hTl
    · -- Fall `T l = l`.
      rcases planeChange_cases l g (T g) h2 with hy | hy | hy | hy
      · exact absurd hy hTg
      · exact absurd (hx.trans hy.symm) hT
      · exact Or.inl ⟨hx, hy⟩
      · exact Or.inr (Or.inl ⟨hx, hy⟩)
    · -- Fall `T l = g`.
      rcases planeChange_cases l g (T g) h2 with hy | hy | hy | hy
      · exact absurd hy hTg
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hy⟩)))
      · exact absurd (hx.trans hy.symm) hT
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hy⟩))))
    · -- Fall `T l = l + g`.
      rcases planeChange_cases l g (T g) h2 with hy | hy | hy | hy
      · exact absurd hy hTg
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, hy⟩))))
      · exact Or.inr (Or.inr (Or.inl ⟨hx, hy⟩))
      · exact absurd (hx.trans hy.symm) hT
  · have hL := planeBasis_mem_left l g
    have hG := planeBasis_mem_right l g
    have hS := planeCycle_mem_add l g
    -- Zugehörigkeit überträgt sich entlang einer Gleichung.
    have key : ∀ m n : Covec d, m = n →
        n ∈ Submodule.span F ({l,g} : Set (Covec d)) →
        m ∈ Submodule.span F ({l,g} : Set (Covec d)) := by
      intro m n e hn
      rw [e]
      exact hn
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨key _ _ h1 hL, key _ _ h2 hG⟩
    · exact ⟨key _ _ h1 hL, key _ _ h2 hS⟩
    · exact ⟨key _ _ h1 hS, key _ _ h2 hG⟩
    · exact ⟨key _ _ h1 hG, key _ _ h2 hL⟩
    · exact ⟨key _ _ h1 hG, key _ _ h2 hS⟩
    · exact ⟨key _ _ h1 hS, key _ _ h2 hL⟩

/-- Aus `T (T v) = v + T v` folgt, dass `T` auf `v` die Ordnung drei hat. -/
theorem planeCycle_cube (T : Covec d ≃ₗ[F] Covec d) (v : Covec d)
    (hc : T (T v) = v + T v) : T (T (T v)) = v := by
  rw [hc, map_add, hc, add_left_comm, planeCycle_twice (T v), add_zero]

/-- Gilt `T (T v) = v + T v` für ein `v ≠ 0`, so spannen `v` und `T v` eine
stabile Ebene auf, in der `T` nur die Null festhält. -/
theorem planeCycle (T : Covec d ≃ₗ[F] Covec d) (v : Covec d)
    (hv : v ≠ 0) (hc : T (T v) = v + T v) :
    v ≠ T v ∧ planeStable T v (T v) ∧
      ∀ z ∈ Submodule.span F ({v,T v} : Set (Covec d)), T z = z → z = 0 := by
  have hne : v ≠ T v := by
    intro h
    have e : T (T v) = T v := congrArg (⇑T) h.symm
    have e1 : v + T v = 0 + T v := (hc.symm.trans e).trans (zero_add (T v)).symm
    exact hv (add_right_cancel e1)
  refine ⟨hne, ?_, ?_⟩
  · unfold planeStable
    refine ⟨planeBasis_mem_right v (T v), ?_⟩
    rw [hc]
    exact planeCycle_mem_add v (T v)
  · intro z hz hfix
    rcases planeChange_cases v (T v) z hz with h | h | h | h
    · exact h
    · -- Fall `z = v`.
      rw [h] at hfix
      exact absurd hfix.symm hne
    · -- Fall `z = T v`.
      rw [h, hc] at hfix
      have e1 : v + T v = 0 + T v := hfix.trans (zero_add (T v)).symm
      exact absurd (add_right_cancel e1) hv
    · -- Fall `z = v + T v`.
      rw [h, map_add, hc] at hfix
      have e1 : T v + (v + T v) = 0 + (v + T v) :=
        hfix.trans (zero_add (v + T v)).symm
      exact absurd (planeCycle_zero T (add_right_cancel e1)) hv

end Gruppen2048.Binary.Third
