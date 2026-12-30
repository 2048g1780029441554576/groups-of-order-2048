module

public import Gruppen2048.PcLayerRows

/-!
# Die eindimensionalen Faktoren einer geprüften Zeile

Wir realisieren die vorgegebene Maskenbasis über der markierten
Elterngruppe. Das Modell besitzt den Code der Zeile. Damit lässt sich
seine Projektion auf jede Gruppe mit diesem Code übertragen, samt der
Charakterisierung der Faktoren durch die nichtleeren Teilsummen.
-/

@[expose] public section

namespace Gruppen2048.PC

theorem LayerRow.factors {p : List ℕ} {t : Code → ℕ → Bool} {rs ss : Code}
    {k : ℕ} {bs : List ℕ} {G H : Type} [Group G] [Group H] {xs : List H}
    (h : LayerRow t k rs bs ss) (hp : Presents rs xs) (hh : HasShape H p)
    (hpos : 0 < p.length) (hr : Ready p t rs) (hg : HasCode G ss) :
    ∃ φ : G →* H, Function.Surjective φ ∧ Nat.card φ.ker = 2^k ∧
      ∀ a ∈ normalBits rs, t rs a = true → (HasLine φ rs xs a ↔ a ∈ (combos bs).tail) := by
  obtain ⟨K,_,_,ψ,hm⟩ := hp.realize_masks hr.1 bs.get h.normal_get
  have ht : (maskLines bs.get).all (t rs) = true := by
    rw [maskLines_get]
    exact h.grows
  have hc : HasCode K ss :=
    ShowsLines.code (ShowsLines.of_list h.shows) hp hh hpos hr h.normal_get ht hm
  obtain ⟨e⟩ := hg.equiv hc
  let φ := ψ.comp e.toMonoidHom
  obtain ⟨hψ,hk⟩ := hm.projection
  refine ⟨φ,hψ.comp e.surjective,?_,?_⟩
  · have ek : φ.ker ≃ ψ.ker := e.toEquiv.subtypeEquiv (fun _ => Iff.rfl)
    rw [Nat.card_congr ek,hk,h.length]
  · intro a ha hat
    rw [← HasLine.equiv_iff (φ := ψ) (χ := φ) e (fun _ => rfl),
      hm.line_iff hp hh hpos hr h.normal_get ha hat,maskLines_get]

end Gruppen2048.PC
