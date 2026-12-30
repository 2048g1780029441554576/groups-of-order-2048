module

public import Gruppen2048.CubicLineTensor
public import Gruppen2048.CubicLineSupport

/-!
# Basen zweidimensionaler Träger

Ein zweidimensionaler Teilraum `L` von `Target d` besitzt entweder eine Basis
der Gestalt `(l,1), (g,1)` mit `l ≠ g`, oder er liegt ganz in der ersten
Komponente und hat eine Basis `(l,0), (g,0)`. Im zweiten Fall gibt es Vektoren
`z` und `w`, die zu `l` und `g` dual sind.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third

/-! ### Erzeugnisse von zwei Vektoren -/

section Pair

variable {M : Type*} [AddCommGroup M] [Module F M]

/-- Der erste Vektor liegt im Erzeugnis des Paares. -/
theorem planeBasis_mem_left (u v : M) :
    u ∈ Submodule.span F ({u, v} : Set M) :=
  Submodule.subset_span (Set.mem_insert _ _)

/-- Der zweite Vektor liegt im Erzeugnis des Paares. -/
theorem planeBasis_mem_right (u v : M) :
    v ∈ Submodule.span F ({u, v} : Set M) :=
  Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- Ein Teilraum, der beide Vektoren enthält, enthält ihr Erzeugnis. -/
theorem planeBasis_span_le {u v : M} {S : Submodule F M}
    (hu : u ∈ S) (hv : v ∈ S) :
    Submodule.span F ({u, v} : Set M) ≤ S :=
  Submodule.span_le.2
    (Set.insert_subset_iff.2 ⟨hu, Set.singleton_subset_iff.2 hv⟩)

/-- Die Reihenfolge der Erzeuger spielt keine Rolle. -/
theorem planeBasis_span_swap (u v : M) :
    Submodule.span F ({u, v} : Set M) = Submodule.span F ({v, u} : Set M) :=
  congrArg (Submodule.span F) (Set.pair_comm u v)

/-- Der zweite Erzeuger darf durch die Summe beider ersetzt werden. -/
theorem planeBasis_span_add (u v : M) :
    Submodule.span F ({u, v} : Set M) =
      Submodule.span F ({u, v + u} : Set M) := by
  apply le_antisymm
  · refine planeBasis_span_le (planeBasis_mem_left _ _) ?_
    have hm := Submodule.sub_mem _
      (planeBasis_mem_right u (v + u)) (planeBasis_mem_left u (v + u))
    rwa [add_sub_cancel_right] at hm
  · exact planeBasis_span_le (planeBasis_mem_left _ _)
      (Submodule.add_mem _ (planeBasis_mem_right _ _) (planeBasis_mem_left _ _))

/-- Ein zweidimensionaler Teilraum wird von zwei verschiedenen, von null
verschiedenen Vektoren erzeugt. -/
theorem planeBasis_generators (L : Submodule F M)
    (h : Module.finrank F L = 2) :
    ∃ u v : M, u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧
      L = Submodule.span F ({u, v} : Set M) := by
  have hfin : Module.Finite F L :=
    Module.finite_of_finrank_pos (lt_of_lt_of_eq Nat.two_pos h.symm)
  obtain ⟨b⟩ : Nonempty (Module.Basis (Fin 2) F L) :=
    ⟨Module.finBasisOfFinrankEq F L h⟩
  have hne : ((b 0 : L) : M) ≠ ((b 1 : L) : M) := by
    intro e
    have h01 : (0 : Fin 2) = 1 := b.injective (Subtype.ext e)
    exact absurd h01 (by decide)
  -- Jedes Element ist eine Linearkombination der beiden Basisvektoren.
  have hspan : ∀ y : L, (y : M) ∈
      Submodule.span F ({((b 0 : L) : M), ((b 1 : L) : M)} : Set M) := by
    intro y
    have hs := b.sum_repr y
    rw [Fin.sum_univ_two] at hs
    have hv : (b.repr y 0) • ((b 0 : L) : M) + (b.repr y 1) • ((b 1 : L) : M)
        = (y : M) := congrArg Subtype.val hs
    have hm := Submodule.add_mem _
      (Submodule.smul_mem _ (b.repr y 0)
        (planeBasis_mem_left ((b 0 : L) : M) ((b 1 : L) : M)))
      (Submodule.smul_mem _ (b.repr y 1)
        (planeBasis_mem_right ((b 0 : L) : M) ((b 1 : L) : M)))
    rw [hv] at hm
    exact hm
  refine ⟨((b 0 : L) : M), ((b 1 : L) : M),
    fun e => b.ne_zero 0 (Subtype.ext e),
    fun e => b.ne_zero 1 (Subtype.ext e), hne, le_antisymm ?_ ?_⟩
  · intro x hx
    exact hspan ⟨x, hx⟩
  · exact planeBasis_span_le (b 0).2 (b 1).2

end Pair

/-! ### Hilfsaussagen für Skalare und Linearformen -/

variable {d : ℕ}

/-- Der Korrekturterm ist nur für `a = 1` und `c = 0` gleich eins. -/
theorem planeBasis_scalar {a c : F} (h : a + c * a = 1) : a = 1 ∧ c = 0 := by
  rcases scalar_cases a with ha | ha
  · rw [ha, mul_zero, add_zero] at h
    exact absurd h zero_ne_one
  · rcases scalar_cases c with hc | hc
    · exact ⟨ha, hc⟩
    · rw [ha, hc, one_mul] at h
      have h1 : (1 : F) = 0 :=
        add_left_cancel (h.trans (add_zero (1 : F)).symm)
      exact absurd h1 one_ne_zero

/-- Sind `l` und `g` verschieden und `l ≠ 0`, so gibt es eine Stelle, an der
`l` den Wert eins und `g` den Wert null annimmt. -/
theorem planeBasis_separate (l g : Covec d) (hl : l ≠ 0) (hlg : l ≠ g) :
    ∃ z : Vec d, l z = 1 ∧ g z = 0 := by
  obtain ⟨z, hz⟩ := lineTensor_exists g l hl hlg
  exact ⟨z, planeBasis_scalar hz⟩

/-- Verschiebung um eine von null verschiedene Form ändert die Form. -/
theorem planeBasis_shift_ne (l g : Covec d) (hg : g ≠ 0) : l ≠ g + l := by
  intro e
  have e1 : (0 : Covec d) + l = g + l := (zero_add l).trans e
  exact hg (add_right_cancel e1).symm

/-- Bei genau einer skalaren Komponente eins lässt sich der andere Erzeuger
durch die Summe ersetzen. -/
theorem planeBasis_mixed (l g : Covec d) :
    Submodule.span F ({(l, 1), (g, 0)} : Set (Target d)) =
      Submodule.span F ({(l, 1), (g + l, 1)} : Set (Target d)) := by
  have hs := planeBasis_span_add ((l, 1) : Target d) ((g, 0) : Target d)
  have he : ((g, 0) : Target d) + ((l, 1) : Target d) = (g + l, 1) :=
    Prod.ext rfl (zero_add (1 : F))
  rw [he] at hs
  exact hs

/-! ### Die Dichotomie -/

/-- Ein zweidimensionaler Träger hat entweder eine Basis `(l,1), (g,1)` mit
`l ≠ g` oder eine Basis `(l,0), (g,0)` mit dualen Vektoren `z` und `w`. -/
theorem plane_basis {d : ℕ} (L : Submodule F (Target d))
    (h : Module.finrank F L = 2) :
    (∃ l g : Covec d, l ≠ g ∧
      L = Submodule.span F ({(l, 1), (g, 1)} : Set (Target d))) ∨
    (∃ l g : Covec d, ∃ z w : Vec d,
      l z = 1 ∧ g z = 0 ∧ l w = 0 ∧ g w = 1 ∧
      L = Submodule.span F ({(l, 0), (g, 0)} : Set (Target d))) := by
  obtain ⟨⟨l, s⟩, ⟨g, t⟩, hu, hv, huv, hL⟩ := planeBasis_generators L h
  rcases scalar_cases s with rfl | rfl
  · have hl : l ≠ 0 := fun e => hu (Prod.ext e rfl)
    rcases scalar_cases t with rfl | rfl
    · -- Reiner Fall: beide skalaren Komponenten verschwinden.
      right
      have hg : g ≠ 0 := fun e => hv (Prod.ext e rfl)
      have hlg : l ≠ g := fun e => huv (Prod.ext e rfl)
      obtain ⟨z, hz1, hz0⟩ := planeBasis_separate l g hl hlg
      obtain ⟨w, hw1, hw0⟩ := planeBasis_separate g l hg hlg.symm
      exact ⟨l, g, z, w, hz1, hz0, hw0, hw1, hL⟩
    · -- Nur der zweite Erzeuger hat skalare Komponente eins.
      left
      exact ⟨g, l + g, planeBasis_shift_ne g l hl,
        hL.trans ((planeBasis_span_swap _ _).trans (planeBasis_mixed g l))⟩
  · rcases scalar_cases t with rfl | rfl
    · -- Nur der erste Erzeuger hat skalare Komponente eins.
      left
      have hg : g ≠ 0 := fun e => hv (Prod.ext e rfl)
      exact ⟨l, g + l, planeBasis_shift_ne l g hg,
        hL.trans (planeBasis_mixed l g)⟩
    · -- Beide Erzeuger haben bereits die gewünschte Gestalt.
      left
      exact ⟨l, g, fun e => huv (Prod.ext e rfl), hL⟩

end Gruppen2048.Binary.Third
