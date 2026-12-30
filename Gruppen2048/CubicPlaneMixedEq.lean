module

public import Gruppen2048.CubicPlaneMixedSpan
public import Gruppen2048.CubicPlaneChanges
public import Mathlib.Tactic.LinearCombination

/-!
# Gleichheit gemischter Tensoren

Ein gemischter Tensor bestimmt seine beiden Geradentensoren bis auf die
Reihenfolge. Der Träger legt das ungeordnete Paar der Linearformen `l` und `g`
fest, und wegen `l ≠ g` sind die Koeffizienten an jeder Stelle eindeutig.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d : ℕ}

/-- Verschiedene Linearformen unterscheiden sich an einer Stelle um eins. -/
theorem mixedEq_exists_sub (l g : Covec d) (hne : l ≠ g) :
    ∃ y : Vec d, l y - g y = 1 := by
  by_contra hn
  apply hne
  apply LinearMap.ext
  intro y
  rcases scalar_cases (l y - g y) with h0 | h1
  · exact sub_eq_zero.1 h0
  · exact absurd ⟨y, h1⟩ hn

/-- Die einzigen Elemente mit zweiter Komponente eins im Erzeugnis von `(l,1)`
und `(g,1)` sind diese beiden Erzeuger. -/
theorem mixedEq_mem (l g m : Covec d)
    (h : ((m, 1) : Target d) ∈
      Submodule.span F ({(l, 1), (g, 1)} : Set (Target d))) :
    m = l ∨ m = g := by
  obtain ⟨p, q, hpq⟩ := Submodule.mem_span_pair.1 h
  have h1 := congrArg Prod.fst hpq
  change p • l + q • g = m at h1
  have h2 := congrArg Prod.snd hpq
  change p * 1 + q * 1 = 1 at h2
  rcases scalar_cases p with hp | hp
  · have hq : q = 1 := by linear_combination h2 - hp
    rw [hp, hq, zero_smul, one_smul, zero_add] at h1
    exact Or.inr h1.symm
  · have hq : q = 0 := by linear_combination h2 - hp
    rw [hp, hq, one_smul, zero_smul, add_zero] at h1
    exact Or.inl h1.symm

/-- Für `l ≠ g` sind die Koeffizienten bezüglich `(l,1)` und `(g,1)`
eindeutig bestimmt. -/
theorem mixedEq_coeffs (l g : Covec d) (hne : l ≠ g) (p q p' q' : F)
    (h : p • ((l, 1) : Target d) + q • ((g, 1) : Target d) =
      p' • ((l, 1) : Target d) + q' • ((g, 1) : Target d)) :
    p = p' ∧ q = q' := by
  obtain ⟨y, h3⟩ := mixedEq_exists_sub l g hne
  have h1 := congrArg (fun t : Target d => t.1 y) h
  change p * l y + q * g y = p' * l y + q' * g y at h1
  have h2 := congrArg Prod.snd h
  change p * 1 + q * 1 = p' * 1 + q' * 1 at h2
  have hp : p = p' := by
    linear_combination h1 - (g y) * h2 - (p - p') * h3
  have hq : q = q' := by
    linear_combination h2 - hp
  exact ⟨hp, hq⟩

/-- Bei festen Trägerformen `l ≠ g` bestimmt der gemischte Tensor beide
Geradentensoren. -/
theorem mixedEq_same (l g a b a' b' : Covec d) (hne : l ≠ g)
    (h : mixedTensor l g a b = mixedTensor l g a' b') :
    lineTensor l a = lineTensor l a' ∧ lineTensor g b = lineTensor g b' := by
  -- Vergleich der Koeffizienten an jeder Stelle.
  have hx : ∀ x : Vec d,
      a x + l x * a x = a' x + l x * a' x ∧
        b x + g x * b x = b' x + g x * b' x := fun x =>
    mixedEq_coeffs l g hne
      (a x + l x * a x) (b x + g x * b x)
      (a' x + l x * a' x) (b' x + g x * b' x) (congrFun h x)
  constructor
  · funext x
    change (a x + l x * a x) • ((l, 1) : Target d) =
      (a' x + l x * a' x) • ((l, 1) : Target d)
    rw [(hx x).1]
  · funext x
    change (b x + g x * b x) • ((g, 1) : Target d) =
      (b' x + g x * b' x) • ((g, 1) : Target d)
    rw [(hx x).2]

/-- Gleiche gemischte Tensoren haben bis auf die Reihenfolge dieselben
Trägerformen. -/
theorem mixedEq_forms (l g a b l' g' a' b' : Covec d)
    (hne' : l' ≠ g') (ha' : a' ≠ 0) (hal' : a' ≠ l')
    (hb' : b' ≠ 0) (hbg' : b' ≠ g')
    (h : mixedTensor l g a b = mixedTensor l' g' a' b') :
    (l' = l ∧ g' = g) ∨ (l' = g ∧ g' = l) := by
  have hm := mixedSpan_generators_mem l' g' a' b' hne' ha' hal' hb' hbg'
  rw [← h] at hm
  have hl := mixedEq_mem l g l' (mixedSpan_le l g a b hm.1)
  have hg := mixedEq_mem l g g' (mixedSpan_le l g a b hm.2)
  rcases hl with hl | hl
  · rcases hg with hg | hg
    · exact absurd (hl.trans hg.symm) hne'
    · exact Or.inl ⟨hl, hg⟩
  · rcases hg with hg | hg
    · exact Or.inr ⟨hl, hg⟩
    · exact absurd (hl.trans hg.symm) hne'

-- Die Voraussetzungen an `a` und `b` werden der Symmetrie halber mitgeführt.

/-- Zwei gemischte Tensoren stimmen genau dann überein, wenn ihre
Geradentensoren bis auf die Reihenfolge übereinstimmen. -/
theorem mixedTensor_eq (l g a b l' g' a' b' : Covec d) (hne : l ≠ g)
    (ha : a ≠ 0) (hal : a ≠ l) (hb : b ≠ 0) (hbg : b ≠ g)
    (hne' : l' ≠ g') (ha' : a' ≠ 0) (hal' : a' ≠ l')
    (hb' : b' ≠ 0) (hbg' : b' ≠ g') :
    mixedTensor l g a b = mixedTensor l' g' a' b' ↔
      (lineTensor l a = lineTensor l' a' ∧
        lineTensor g b = lineTensor g' b') ∨
      (lineTensor l a = lineTensor g' b' ∧
        lineTensor g b = lineTensor l' a') := by
  constructor
  · intro h
    rcases mixedEq_forms l g a b l' g' a' b' hne' ha' hal' hb' hbg' h with
      ⟨hl, hg⟩ | ⟨hl, hg⟩
    · -- Gleiche Reihenfolge der Trägerformen.
      rw [hl, hg] at h ⊢
      exact Or.inl (mixedEq_same l g a b a' b' hne h)
    · -- Vertauschte Reihenfolge der Trägerformen.
      rw [hl, hg] at h ⊢
      exact Or.inr (mixedEq_same l g a b b' a' hne
        (h.trans (mixedTensor_swap g l a' b')))
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · change lineTensor l a + lineTensor g b =
        lineTensor l' a' + lineTensor g' b'
      rw [h1, h2]
    · change lineTensor l a + lineTensor g b =
        lineTensor l' a' + lineTensor g' b'
      rw [h1, h2]
      exact add_comm (lineTensor g' b') (lineTensor l' a')

end Gruppen2048.Binary.Third
