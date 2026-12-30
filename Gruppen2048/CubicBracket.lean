module

public import Gruppen2048.CubicMiddle

/-!
# Die Kommutatorpaarung einer dreistufigen Gruppe

Für g in G und a in der mittleren Schicht P₁ liegt der Kommutator ⁅j a, g⁆
in P₂ und ist damit von der Form z w mit eindeutigem w. Diese Zuordnung ist
in beiden Variablen additiv, hängt in der ersten nur von g modulo P₁
und in der zweiten nur von a modulo P₂ ab. Sie beschreibt die
Konjugationswirkung von G auf P₁ vollständig.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Frame

open scoped commutatorElement

variable {G : Type} [Group G] {d e h : ℕ} {s : Family d e} (A : Frame G s h)

/-- Die Bilder der mittleren Schicht liegen in P₁. -/
theorem j_mem_first (a : A.Middle) : A.j a ∈ series G 1 :=
  (A.point_eq (A.j a)).mp ((A.j_range (A.j a)).mp ⟨a, rfl⟩)

/-- Der Kommutator mit einem Element der mittleren Schicht liegt in P₂. -/
theorem j_bracket_mem (a : A.Middle) (g : G) : ⁅A.j a, g⁆ ∈ series G 2 :=
  LastPair.bracket_mem (i := 1) ⟨A.j a, A.j_mem_first a⟩ g

/-- Jeder solche Kommutator besitzt eine Koordinate in der letzten Schicht. -/
theorem j_bracket_lift (g : G) (a : A.Middle) :
    ∃ w : Vec h, A.z w = ⁅A.j a, g⁆ :=
  (A.z_range _).mpr ((A.q_eq _).mpr (A.j_bracket_mem a g))

/-- Der Kommutator ist multiplikativ im Gruppenelement. -/
theorem j_bracket_mul (a : A.Middle) (g k : G) :
    ⁅A.j a, g * k⁆ = ⁅A.j a, g⁆ * ⁅A.j a, k⁆ :=
  (LastPair.bracketRight (i := 1) A.stop ⟨A.j a, A.j_mem_first a⟩).map_mul g k

/-- Der Kommutator ist additiv in der mittleren Schicht. -/
theorem j_bracket_add (a b : A.Middle) (g : G) :
    ⁅A.j (a + b), g⁆ = ⁅A.j a, g⁆ * ⁅A.j b, g⁆ := by
  have hm : ∀ u v : series G 1,
      ⁅(u : G) * (v : G), g⁆ = ⁅(u : G), g⁆ * ⁅(v : G), g⁆ := by
    intro u v
    rw [← Subgroup.coe_mul]
    exact (LastPair.bracketLeft (i := 1) A.stop g).map_mul u v
  rw [A.j_add]
  exact hm ⟨A.j a, A.j_mem_first a⟩ ⟨A.j b, A.j_mem_first b⟩

/-- Elemente von P₁ kommutieren mit der mittleren Schicht. -/
theorem j_bracket_first (a : A.Middle) (g : G) (hg : A.point g = 0) :
    ⁅A.j a, g⁆ = 1 := by
  have hk := LastPair.first_le_ker (i := 1) A.stop
    ⟨A.j a, A.j_mem_first a⟩ ((A.point_eq g).mp hg)
  exact MonoidHom.mem_ker.mp hk

/-- Elemente der letzten Schicht haben triviale Kommutatoren. -/
theorem j_bracket_last (a : A.Middle) (g : G) (ha : A.proj a = 0) :
    ⁅A.j a, g⁆ = 1 := by
  obtain ⟨w, hw⟩ := (A.inc_exact a).mp ha
  rw [← hw, A.j_inc]
  exact commutatorElement_eq_one_iff_mul_comm.mpr (A.z_central w g).symm

/-- Jedes Bild der letzten Schicht hat das Quadrat eins. -/
theorem z_mul_self (w : Vec h) : A.z w * A.z w = 1 := by
  rw [← A.z_add, twice w, A.z_zero]

/-- Vertauschungsregel: Ist w die Koordinate des Kommutators von j a und g,
so entsteht beim Vertauschen genau der Faktor z w. -/
theorem swap_of_bracket (g : G) (a : A.Middle) (w : Vec h)
    (hw : A.z w = ⁅A.j a, g⁆) :
    g * A.j a = A.j (a + A.inc w) * g := by
  have hk : A.z w * (g * A.j a) = A.j a * g := by
    rw [hw]
    simp only [commutatorElement_def, mul_assoc, inv_mul_cancel_left,
      inv_mul_cancel, mul_one]
  calc
    g * A.j a = A.z w * A.z w * (g * A.j a) := by
      rw [A.z_mul_self w, one_mul]
    _ = A.z w * (A.j a * g) := by rw [mul_assoc, hk]
    _ = A.j a * A.z w * g := by
      rw [← mul_assoc, A.z_central w (A.j a)]
    _ = A.j (a + A.inc w) * g := by rw [A.j_add, A.j_inc]

/-- Existenz der biadditiven Kommutatorpaarung samt Vertauschungsregel. -/
theorem bracket_exists (A : Frame G s h) :
    ∃ f : G → A.Middle → Vec h,
      (∀ g k a, f (g * k) a = f g a + f k a) ∧
      (∀ g a b, f g (a + b) = f g a + f g b) ∧
      (∀ g a, A.point g = 0 → f g a = 0) ∧
      (∀ g a, A.proj a = 0 → f g a = 0) ∧
      (∀ g a, g * A.j a = A.j (a + A.inc (f g a)) * g) := by
  choose f hf using A.j_bracket_lift
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · -- Additivität im Gruppenelement
    intro g k a
    apply A.z_inj
    rw [A.z_add, hf (g * k) a, hf g a, hf k a]
    exact A.j_bracket_mul a g k
  · -- Additivität in der mittleren Schicht
    intro g a b
    apply A.z_inj
    rw [A.z_add, hf g (a + b), hf g a, hf g b]
    exact A.j_bracket_add a b g
  · -- Trivialität auf P₁
    intro g a hg
    apply A.z_inj
    rw [hf g a, A.z_zero]
    exact A.j_bracket_first a g hg
  · -- Trivialität auf der letzten Schicht
    intro g a ha
    apply A.z_inj
    rw [hf g a, A.z_zero]
    exact A.j_bracket_last a g ha
  · -- Vertauschungsregel
    intro g a
    exact A.swap_of_bracket g a (f g a) (hf g a)

end Gruppen2048.Binary.Third.Frame
