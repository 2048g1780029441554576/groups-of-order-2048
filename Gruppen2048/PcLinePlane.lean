module

public import Gruppen2048.PcLayerFactorBound

/-!
# Ebenen aus zulässigen eindimensionalen Faktoren

Zwei zulässige Masken, deren Summe ebenfalls zulässig ist, werden gemeinsam
durch eine Erweiterung mit letzter Schicht der Breite zwei realisiert.
Umgekehrt enthält eine solche Erweiterung mit zwei verschiedenen Faktoren
auch deren Summe, und diese ist wieder zulässig. Die Summe zweier Masken ist
damit durch die Faktoren der Erweiterungen bestimmt. Das ist die Grundlage
für die Linearität beim Wechsel der Markierung.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Zulässig sind genau die normierten Masken, die den Test bestehen. -/
theorem plane_mem_viable {rs : Code} {t : Code → ℕ → Bool} {x : ℕ} :
    x ∈ viable rs t ↔ x ∈ normalBits rs ∧ t rs x = true := by
  unfold viable
  exact List.mem_filter

/-- Die nichtleeren Teilsummen eines Paares. -/
theorem pair_combos_tail (a b : ℕ) :
    (combos [a, b]).tail = [b, a, a ^^^ b] := by
  simp [combos]

/-- Eine Liste normierter Masken, deren nichtleere Teilsummen alle den Test
bestehen, wird durch eine Erweiterung der passenden Breite realisiert.
Jede dieser Teilsummen tritt als eindimensionaler Faktor auf. -/
theorem plane_realize_list {H : Type} [Group H] {rs : Code} {xs : List H}
    {p : List ℕ} {t : Code → ℕ → Bool} {l : List ℕ} {k : ℕ} (hl : l.length = k)
    (hp : Presents rs xs) (hh : HasShape H p) (hr : Ready p t rs)
    (hn : ∀ x ∈ l, x ∈ normalBits rs)
    (ht : ∀ x ∈ (combos l).tail, t rs x = true) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (φ : G →* H),
      HasShape G (p ++ [k]) ∧ Function.Surjective φ ∧ Nat.card φ.ker = 2^k ∧
      ∀ x ∈ (combos l).tail, HasLine φ rs xs x := by
  subst hl
  have hget : ∀ i, l.get i ∈ normalBits rs := fun i => hn _ (List.get_mem ..)
  obtain ⟨G, hG, hF, φ, hm⟩ := hp.realize_masks hr.1 l.get hget
  have hall : (maskLines l.get).all (t rs) = true := by
    rw [maskLines_get]
    exact List.all_eq_true.mpr ht
  obtain ⟨hs, hk⟩ := hm.projection
  refine ⟨G, hG, hF, φ, (hm.shape_iff hp hh hr).mpr hall, hs, hk, ?_⟩
  intro x hx
  have hx' : x ∈ maskLines l.get := by
    rw [maskLines_get]
    exact hx
  exact (hm.line hp hr.1 hget hx').2

/-- Sind `a`, `b` und ihre Summe zulässig, so gibt es eine Erweiterung mit
letzter Schicht der Breite zwei, die alle drei Faktoren besitzt. -/
theorem line_plane {H : Type} [Group H] {rs : Code} {xs : List H} {a b : ℕ}
    {p : List ℕ} {t : Code → ℕ → Bool}
    (hp : Presents rs xs) (hh : HasShape H p) (hr : Ready p t rs)
    (ha : a ∈ viable rs t) (hb : b ∈ viable rs t) (hc : a ^^^ b ∈ viable rs t) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (φ : G →* H),
      HasShape G (p ++ [2]) ∧ Function.Surjective φ ∧ Nat.card φ.ker = 2^2 ∧
      HasLine φ rs xs a ∧ HasLine φ rs xs b ∧ HasLine φ rs xs (a ^^^ b) := by
  have ha' := plane_mem_viable.mp ha
  have hb' := plane_mem_viable.mp hb
  have hc' := plane_mem_viable.mp hc
  have hn : ∀ x ∈ [a, b], x ∈ normalBits rs := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · rw [h]
      exact ha'.1
    · rw [h]
      exact hb'.1
  have ht : ∀ x ∈ (combos [a, b]).tail, t rs x = true := by
    intro x hx
    rw [pair_combos_tail] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h
    · rw [h]
      exact hb'.2
    · rw [h]
      exact ha'.2
    · rw [h]
      exact hc'.2
  have hlen : [a, b].length = 2 := rfl
  obtain ⟨G, hG, hF, φ, hs, hφ, hk, hl⟩ := plane_realize_list hlen hp hh hr hn ht
  have hma : a ∈ (combos [a, b]).tail := by
    rw [pair_combos_tail]
    simp
  have hmb : b ∈ (combos [a, b]).tail := by
    rw [pair_combos_tail]
    simp
  have hmc : a ^^^ b ∈ (combos [a, b]).tail := by
    rw [pair_combos_tail]
    simp
  exact ⟨G, hG, hF, φ, hs, hφ, hk, hl a hma, hl b hmb, hl (a ^^^ b) hmc⟩

/-- Besitzt eine Erweiterung mit letzter Schicht der Breite zwei die
verschiedenen zulässigen Faktoren `a` und `b`, so ist auch ihre Summe
zulässig und ein Faktor derselben Erweiterung. -/
theorem plane_xor {G H : Type} [Group G] [Finite G] [Group H] {rs : Code}
    {xs : List H} {a b : ℕ} {p : List ℕ} {t : Code → ℕ → Bool} {φ : G →* H}
    (hp : Presents rs xs) (hh : HasShape H p) (hpos : 0 < p.length)
    (hr : Ready p t rs) (hg : HasShape G (p ++ [2]))
    (hφ : Function.Surjective φ) (hk : Nat.card φ.ker = 2^2)
    (ha : a ∈ viable rs t) (hb : b ∈ viable rs t) (hne : a ≠ b)
    (h1 : HasLine φ rs xs a) (h2 : HasLine φ rs xs b) :
    a ^^^ b ∈ viable rs t ∧ HasLine φ rs xs (a ^^^ b) := by
  have ha' := plane_mem_viable.mp ha
  have hb' := plane_mem_viable.mp hb
  obtain ⟨d, hd, _, K, _, _, ψ, e, he, hm⟩ := hg.realized_masks hh φ hφ hk hp hr
  -- Alle nichtleeren Teilsummen der Maskenbasis bestehen den Test.
  have hK : HasShape K (p ++ [2]) := hg.iso e
  have ht := List.all_eq_true.mp ((hm.shape_iff hp hh hr).mp hK)
  -- Beide Faktoren werden auf das Modell übertragen und dort abgelesen.
  have h1' : a ∈ maskLines d :=
    (hm.line_iff hp hh hpos hr hd ha'.1 ha'.2).mp
      ((HasLine.equiv_iff (φ := ψ) (χ := φ) e he).mpr h1)
  have h2' : b ∈ maskLines d :=
    (hm.line_iff hp hh hpos hr hd hb'.1 hb'.2).mp
      ((HasLine.equiv_iff (φ := ψ) (χ := φ) e he).mpr h2)
  have hx : a ^^^ b ∈ maskLines d := maskLines_xor h1' h2' hne
  obtain ⟨hn, hl⟩ := hm.line hp hr.1 hd hx
  exact ⟨plane_mem_viable.mpr ⟨hn, ht _ hx⟩,
    (HasLine.equiv_iff (φ := ψ) (χ := φ) e he).mp hl⟩

end Gruppen2048.PC
