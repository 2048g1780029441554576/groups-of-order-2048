module

public import Gruppen2048.CubicMoves

/-! Verträglichkeit der Basiswechselwirkung mit Verschiebungen. Wird der
quadratische Parameter der Quelle um `c` verschoben, so verschiebt sich der
Parameter des Ziels um die transportierte Form `changeColumns g.1 g.2.2 c`.
Auf den Quotienten nach den Scherungen ist die Wirkung daher affin, und ihr
linearer Anteil hängt nur von `g` ab. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Datum

open Layers Layers.Model

variable {d e h : ℕ} {A D J : Datum d e h} {g k : Changes3 d e h}
    {a b c z : Pair d → Vec h}

/-- Eine Verschiebung der Quelle um `c` wird durch dieselben Zeugen `f` und `l`
in die transportierte Verschiebung des Ziels überführt. -/
theorem Sends.add (p : A.Sends D g a b) (c : Pair d → Vec h) :
    A.Sends D g (a + c) (b + changeColumns g.1 g.2.2 c) := by
  obtain ⟨f, l, m⟩ := p
  refine ⟨f, l, ⟨⟨m.quad_eq, m.square_eq, m.action_eq⟩, m.inc_eq, m.proj_eq, m.zero,
    m.cross_eq, ?_⟩⟩
  intro x
  -- Diagonale des verschobenen Kozykels in der Quelle
  have h1 : A.kernel.shifted A.start (a + c) x x =
      A.kernel.shifted A.start a x x + A.kernel.inc (diag c x) := by
    rw [shifted_diag, shifted_diag, diag_add, map_add A.kernel.inc, add_assoc]
  -- Diagonale des verschobenen Kozykels im Ziel
  have h2 : D.kernel.shifted D.start (b + changeColumns g.1 g.2.2 c) (g.1 x) (g.1 x) =
      D.kernel.shifted D.start b (g.1 x) (g.1 x) + D.kernel.inc (g.2.2 (diag c x)) := by
    rw [shifted_diag, shifted_diag, diag_add, changeColumns_diag,
      map_add D.kernel.inc, add_assoc]
  have h3 := m.diag_eq x
  have h4 := m.inc_eq (diag c x)
  rw [h1, h2, map_add f, h3, h4]
  abel

/-- Die Differenz zweier Bildpunkte ist der Transport der Differenz der
Urbilder. Insbesondere hängt sie nicht von den gewählten Zeugen ab. -/
theorem Sends.linear (p : A.Sends D g a b) (q : A.Sends D g c z) :
    D.point (z - b) = D.point (changeColumns g.1 g.2.2 (c - a)) := by
  have hc : a + (c - a) = c := by abel
  -- Verschiebe den ersten Transport so, dass beide Quellen übereinstimmen
  have hs := p.add (c - a)
  rw [hc] at hs
  have ht := q.target_unique hs
  -- Beide Gleichungen bedeuten dieselbe Zugehörigkeit zum Untermodul
  unfold point at ht ⊢
  rw [Submodule.Quotient.eq] at ht ⊢
  rw [sub_sub]
  exact ht

end Gruppen2048.Binary.Third.Datum
