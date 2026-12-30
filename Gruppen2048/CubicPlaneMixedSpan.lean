module

public import Gruppen2048.CubicPlaneForms

/-!
# Der Träger gemischter Tensoren

Für `l ≠ g` und Linearformen `a ∉ {0, l}`, `b ∉ {0, g}` ist der Träger des
gemischten Tensors `mixedTensor l g a b` die volle Ebene, die von `(l,1)` und
`(g,1)` erzeugt wird. Entscheidend ist, dass die beiden Koeffizienten
`a x + l x * a x` und `b x + g x * b x` nicht null und voneinander
verschieden sind.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third

/-! ### Zwei verschiedene Koeffizientenfunktionen -/

section Coefficients

variable {X M : Type*} [AddCommGroup M] [Module F M]

/-- Enthält ein Teilraum alle Kombinationen `p x • u + q x • v` und sind `p`
und `q` nicht null und verschieden, so enthält er beide Vektoren. -/
theorem mixedSpan_pair_mem (S : Submodule F M) (u v : M) (p q : X → F)
    (hS : ∀ x, p x • u + q x • v ∈ S)
    (hp : ∃ x, p x = 1) (hq : ∃ x, q x = 1) (hpq : ∃ x, p x ≠ q x) :
    u ∈ S ∧ v ∈ S := by
  -- Aus dem ersten Vektor erhält man den zweiten.
  have huv : u ∈ S → v ∈ S := by
    intro hu
    obtain ⟨x, hx⟩ := hq
    have h := S.sub_mem (hS x) (S.smul_mem (p x) hu)
    rw [add_sub_cancel_left, hx, one_smul] at h
    exact h
  -- Aus dem zweiten Vektor erhält man den ersten.
  have hvu : v ∈ S → u ∈ S := by
    intro hv
    obtain ⟨x, hx⟩ := hp
    have h := S.sub_mem (hS x) (S.smul_mem (q x) hv)
    rw [add_sub_cancel_right, hx, one_smul] at h
    exact h
  -- An einer Stelle mit `p x ≠ q x` tritt genau ein Vektor auf.
  obtain ⟨x, hx⟩ := hpq
  have h := hS x
  rcases scalar_cases (p x) with h0 | h1
  · rcases scalar_cases (q x) with k0 | k1
    · exact absurd (h0.trans k0.symm) hx
    · rw [h0, k1, zero_smul, zero_add, one_smul] at h
      exact ⟨hvu h, h⟩
  · rcases scalar_cases (q x) with k0 | k1
    · rw [h1, k0, one_smul, zero_smul, add_zero] at h
      exact ⟨h, huv h⟩
    · exact absurd (h1.trans k1.symm) hx

end Coefficients

/-! ### Die Koeffizienten des gemischten Tensors -/

variable {d : ℕ}

/-- Der gemischte Tensor als Kombination der beiden Erzeuger. -/
theorem mixedSpan_apply (l g a b : Covec d) (x : Vec d) :
    mixedTensor l g a b x =
      (a x + l x * a x) • ((l, 1) : Target d) +
        (b x + g x * b x) • ((g, 1) : Target d) := rfl

/-- Stimmen die Koeffizienten überall überein, so kann es neben einer
gemeinsamen Stelle `x` mit Wert eins keine Stelle `z` mit `l z = 1` und
`g z = 0` geben. -/
theorem mixedSpan_clash (l g a b : Covec d)
    (he : ∀ x : Vec d, a x + l x * a x = b x + g x * b x)
    {x z : Vec d} (hlx : l x = 0) (hgx : g x = 0) (hbx : b x = 1)
    (hlz : l z = 1) (hgz : g z = 0) : False := by
  rcases scalar_cases (b z) with h0 | h1
  · -- Hier hat der zweite Koeffizient an der Stelle `x + z` den Wert eins.
    have hbs : b (x + z) = b x + b z := LinearMap.map_add b x z
    have hgs : g (x + z) = g x + g z := LinearMap.map_add g x z
    have hls : l (x + z) = l x + l z := LinearMap.map_add l x z
    rw [hbx, h0, add_zero] at hbs
    rw [hgx, hgz, add_zero] at hgs
    rw [hlx, hlz, zero_add] at hls
    have hv : b (x + z) + g (x + z) * b (x + z) = 1 := by
      rw [hbs, hgs, zero_mul, add_zero]
    have hl0 : l (x + z) = 0 := (planeBasis_scalar ((he (x + z)).trans hv)).2
    have h10 : (1 : F) = 0 := hls.symm.trans hl0
    exact absurd h10 one_ne_zero
  · -- Hier hat der zweite Koeffizient bereits an der Stelle `z` den Wert eins.
    have hv : b z + g z * b z = 1 := by
      rw [h1, hgz, zero_mul, add_zero]
    have hl0 : l z = 0 := (planeBasis_scalar ((he z).trans hv)).2
    have h10 : (1 : F) = 0 := hlz.symm.trans hl0
    exact absurd h10 one_ne_zero

/-- Für `l ≠ g` sind die beiden Koeffizienten verschieden, sobald der erste
nicht verschwindet. -/
theorem mixedSpan_coeff_ne (l g a b : Covec d) (hne : l ≠ g)
    (ha : a ≠ 0) (hal : a ≠ l) :
    ∃ x : Vec d, a x + l x * a x ≠ b x + g x * b x := by
  by_contra hn
  have he : ∀ x : Vec d, a x + l x * a x = b x + g x * b x := fun x =>
    Classical.byContradiction (fun hx => hn ⟨x, hx⟩)
  -- Eine gemeinsame Stelle, an der beide Koeffizienten eins sind.
  obtain ⟨x, hx⟩ := lineTensor_exists l a ha hal
  obtain ⟨hax, hlx⟩ := planeBasis_scalar hx
  obtain ⟨hbx, hgx⟩ := planeBasis_scalar ((he x).symm.trans hx)
  -- Eine Stelle, an der sich `l` und `g` unterscheiden.
  have hz : ∃ z : Vec d, l z ≠ g z := by
    by_contra hm
    apply hne
    refine LinearMap.ext fun z => ?_
    exact Classical.byContradiction (fun hz => hm ⟨z, hz⟩)
  obtain ⟨z, hz⟩ := hz
  rcases scalar_cases (l z) with l0 | l1
  · rcases scalar_cases (g z) with g0 | g1
    · exact hz (l0.trans g0.symm)
    · exact mixedSpan_clash g l b a (fun y => (he y).symm) hgx hlx hax g1 l0
  · rcases scalar_cases (g z) with g0 | g1
    · exact mixedSpan_clash l g a b he hlx hgx hbx l1 g0
    · exact hz (l1.trans g1.symm)

/-! ### Der Träger -/

/-- Jeder Wert des gemischten Tensors liegt im Erzeugnis von `(l,1)` und
`(g,1)`. -/
theorem mixedSpan_value_mem (l g a b : Covec d) (x : Vec d) :
    mixedTensor l g a b x ∈
      Submodule.span F ({(l, 1), (g, 1)} : Set (Target d)) := by
  rw [mixedSpan_apply]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (planeBasis_mem_left _ _))
    (Submodule.smul_mem _ _ (planeBasis_mem_right _ _))

/-- Der Träger des gemischten Tensors liegt stets im Erzeugnis von `(l,1)`
und `(g,1)`. -/
theorem mixedSpan_le (l g a b : Covec d) :
    tensorSpan (mixedTensor l g a b) ≤
      Submodule.span F ({(l, 1), (g, 1)} : Set (Target d)) := by
  change Submodule.span F (Set.range (mixedTensor l g a b)) ≤ _
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, rfl⟩
  exact mixedSpan_value_mem l g a b x

/-- Unter den Voraussetzungen an `a` und `b` liegen beide Erzeuger im Träger
des gemischten Tensors. -/
theorem mixedSpan_generators_mem (l g a b : Covec d) (hne : l ≠ g)
    (ha : a ≠ 0) (hal : a ≠ l) (hb : b ≠ 0) (hbg : b ≠ g) :
    ((l, 1) : Target d) ∈ tensorSpan (mixedTensor l g a b) ∧
      ((g, 1) : Target d) ∈ tensorSpan (mixedTensor l g a b) := by
  have hS : ∀ x : Vec d,
      (a x + l x * a x) • ((l, 1) : Target d) +
        (b x + g x * b x) • ((g, 1) : Target d) ∈
          tensorSpan (mixedTensor l g a b) := by
    intro x
    have hx : mixedTensor l g a b x ∈ tensorSpan (mixedTensor l g a b) :=
      Submodule.subset_span (Set.mem_range_self x)
    rw [mixedSpan_apply] at hx
    exact hx
  exact mixedSpan_pair_mem (tensorSpan (mixedTensor l g a b))
    ((l, 1) : Target d) ((g, 1) : Target d)
    (fun x : Vec d => a x + l x * a x) (fun x : Vec d => b x + g x * b x)
    hS (lineTensor_exists l a ha hal) (lineTensor_exists g b hb hbg)
    (mixedSpan_coeff_ne l g a b hne ha hal)

/-- Der Träger des gemischten Tensors ist die von `(l,1)` und `(g,1)`
erzeugte Ebene. -/
theorem mixedTensor_span (l g a b : Covec d) (hne : l ≠ g)
    (ha : a ≠ 0) (hal : a ≠ l) (hb : b ≠ 0) (hbg : b ≠ g) :
    tensorSpan (mixedTensor l g a b) =
      Submodule.span F ({(l, 1), (g, 1)} : Set (Target d)) := by
  obtain ⟨hu, hv⟩ := mixedSpan_generators_mem l g a b hne ha hal hb hbg
  exact le_antisymm (mixedSpan_le l g a b) (planeBasis_span_le hu hv)

end Gruppen2048.Binary.Third
