module

public import Gruppen2048.PcLayerModel
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace Gruppen2048.PC

/-- Anzahl der Elemente, deren Quadrat gleich `y` oder gleich `z` ist. -/
noncomputable def rootN {G : Type} [Group G] (y z : G) : ℕ :=
  Nat.card {x : G // x^2 = y ∨ x^2 = z}

/-- Wurzelsignatur eines Tripels `(w, a, b)`. -/
noncomputable def rootSignature {G : Type} [Group G] (w a b : G) : List ℕ :=
  [rootN 1 1 (G := G), rootN w w, rootN a b, rootN (w*a) (w*b), rootN (w*a*b) (w*a*b)]

/-- Charakterisierung der Tripel: `w` ist der einzige nichttriviale Kommutatorwert
auf `series G 1`, und `1, a, b` sind genau die achten Potenzen in `G`. -/
def RootData {G : Type} [Group G] (w a b : G) : Prop :=
  (w ≠ 1 ∧ (∃ x ∈ series G 1, ∃ y ∈ series G 1, x*y = w * (y*x)) ∧
    ∀ x ∈ series G 1, ∀ y ∈ series G 1, x*y = y*x ∨ x*y = w * (y*x)) ∧
  a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b ∧ a*b=b*a ∧
  (∀ t : G, (∃ x : G, x^8 = t) ↔ t = 1 ∨ t = a ∨ t = b)

/-- Die Wurzelanzahl ist symmetrisch in beiden Argumenten. -/
theorem rootN_comm {G : Type} [Group G] (y z : G) : rootN y z = rootN z y := by
  have h : (fun x : G => x^2 = y ∨ x^2 = z) = (fun x : G => x^2 = z ∨ x^2 = y) :=
    funext fun _ => propext or_comm
  exact congrArg (fun p : G → Prop => Nat.card {x : G // p x}) h

/-- Für vertauschbare `a`, `b` ändert das Vertauschen die Signatur nicht. -/
theorem rootSignature_swap {G : Type} [Group G] (w : G) {a b : G} (hc : a*b = b*a) :
    rootSignature w a b = rootSignature w b a := by
  have e : w*a*b = w*b*a := by
    rw [mul_assoc w a b, hc, ← mul_assoc w b a]
  unfold rootSignature
  rw [rootN_comm a b, rootN_comm (w*a) (w*b), e]

/-- Das Element `w` ist durch die Gruppe eindeutig bestimmt. -/
theorem RootData.w_unique {G : Type} [Group G] {w a b w' a' b' : G}
    (h : RootData w a b) (h' : RootData w' a' b') : w = w' := by
  obtain ⟨⟨hw, ⟨x, hx, y, hy, hxy⟩, _⟩, _⟩ := h
  obtain ⟨⟨_, _, hcom'⟩, _⟩ := h'
  rcases hcom' x hx y hy with e | e
  · -- Vertauschen `x` und `y`, so wäre `w = 1`.
    exact absurd (mul_right_cancel (hxy.symm.trans (e.trans (one_mul (y*x)).symm))) hw
  · exact mul_right_cancel (hxy.symm.trans e)

/-- Das ungeordnete Paar `{a, b}` ist durch die Gruppe eindeutig bestimmt. -/
theorem RootData.pair_unique {G : Type} [Group G] {w a b w' a' b' : G}
    (h : RootData w a b) (h' : RootData w' a' b') :
    (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  obtain ⟨_, ha, hb, hab, _, hp⟩ := h
  obtain ⟨_, _, _, _, _, hp'⟩ := h'
  -- Beide Elemente sind achte Potenzen und liegen daher in `{1, a', b'}`.
  have ea : a = 1 ∨ a = a' ∨ a = b' := (hp' a).1 ((hp a).2 (Or.inr (Or.inl rfl)))
  have eb : b = 1 ∨ b = a' ∨ b = b' := (hp' b).1 ((hp b).2 (Or.inr (Or.inr rfl)))
  rcases ea with ea | ea | ea
  · exact absurd ea ha
  · rcases eb with eb | eb | eb
    · exact absurd eb hb
    · exact absurd (ea.trans eb.symm) hab
    · exact Or.inl ⟨ea, eb⟩
  · rcases eb with eb | eb | eb
    · exact absurd eb hb
    · exact Or.inr ⟨ea, eb⟩
    · exact absurd (ea.trans eb.symm) hab

/-- Zwei Tripel mit `RootData` in derselben Gruppe haben dieselbe Wurzelsignatur. -/
theorem RootData.unique {G : Type} [Group G] {w a b w' a' b' : G}
    (h : RootData w a b) (h' : RootData w' a' b') :
    rootSignature w a b = rootSignature w' a' b' := by
  have hw : w = w' := h.w_unique h'
  have hpair := h.pair_unique h'
  obtain ⟨_, _, _, _, hc, _⟩ := h
  rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [hw, ha, hb]
  · -- Im vertauschten Fall hilft die Symmetrie der Signatur.
    rw [← hw, ← ha, ← hb]
    exact rootSignature_swap w hc

end Gruppen2048.PC
