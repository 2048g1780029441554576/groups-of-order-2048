module

public import Gruppen2048.PcLayerRows

/-!
# Schranke für die eindimensionalen Faktoren einer Schicht

Eine Gruppe mit letzter Schicht der Breite `k` besitzt über der markierten
Elterngruppe höchstens `2^k - 1` zulässige eindimensionale Faktoren. Wir
realisieren die Gruppe durch ein Maskenmodell und lesen die Faktoren als
nichtleere Teilsummen der Maskenbasis ab. Wird die Schranke von einer
Liste erreicht, so enthält diese bereits alle zulässigen Faktoren.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Die zulässigen Faktoren einer Projektion sind genau die nichtleeren
Teilsummen einer geeigneten Maskenbasis. -/
theorem layer_line_masks {G H : Type} [Group G] [Finite G] [Group H] {p : List ℕ}
    {k : ℕ} {rs : Code} {xs : List H} {t : Code → ℕ → Bool} {φ : G →* H}
    (hg : HasShape G (p ++ [k])) (hh : HasShape H p) (hpos : 0 < p.length)
    (hφ : Function.Surjective φ) (hk : Nat.card φ.ker = 2^k)
    (hp : Presents rs xs) (hr : Ready p t rs) :
    ∃ b : Fin k → ℕ, ∀ a ∈ normalBits rs, t rs a = true →
      (HasLine φ rs xs a ↔ a ∈ maskLines b) := by
  obtain ⟨b,hb,_,K,_,_,ψ,e,he,hm⟩ := hg.realized_masks hh φ hφ hk hp hr
  refine ⟨b,?_⟩
  intro a ha hat
  -- Der Faktor wird entlang des Isomorphismus auf das Modell übertragen.
  exact (HasLine.equiv_iff (φ := ψ) (χ := φ) e he).symm.trans
    (hm.line_iff hp hh hpos hr hb ha hat)

/-- Eine duplikatfreie Liste zulässiger Faktoren hat höchstens
`2^k - 1` Einträge. -/
theorem layer_line_bound {G H : Type} [Group G] [Finite G] [Group H] {p : List ℕ}
    {k : ℕ} {rs : Code} {xs : List H} {t : Code → ℕ → Bool} {φ : G →* H}
    (hg : HasShape G (p ++ [k])) (hh : HasShape H p) (hpos : 0 < p.length)
    (hφ : Function.Surjective φ) (hk : Nat.card φ.ker = 2^k)
    (hp : Presents rs xs) (hr : Ready p t rs) {vs : List ℕ} (hn : vs.Nodup)
    (hv : ∀ a ∈ vs, a ∈ normalBits rs ∧ t rs a = true ∧ HasLine φ rs xs a) :
    vs.length + 1 ≤ 2^k := by
  obtain ⟨b,hb⟩ := layer_line_masks hg hh hpos hφ hk hp hr
  have hsub : vs ⊆ maskLines b := by
    intro a ha
    obtain ⟨han,hat,hal⟩ := hv a ha
    exact (hb a han hat).mp hal
  have hle : vs.length ≤ (maskLines b).length := (List.Nodup.subperm hn hsub).length_le
  exact (Nat.add_le_add_right hle 1).trans (le_of_eq (maskLines_length b))

/-- Erreicht eine duplikatfreie Liste zulässiger Faktoren die Schranke,
so enthält sie jeden zulässigen Faktor. -/
theorem layer_line_exhaust {G H : Type} [Group G] [Finite G] [Group H] {p : List ℕ}
    {k : ℕ} {rs : Code} {xs : List H} {t : Code → ℕ → Bool} {φ : G →* H}
    (hg : HasShape G (p ++ [k])) (hh : HasShape H p) (hpos : 0 < p.length)
    (hφ : Function.Surjective φ) (hk : Nat.card φ.ker = 2^k)
    (hp : Presents rs xs) (hr : Ready p t rs) {vs : List ℕ} (hn : vs.Nodup)
    (hv : ∀ a ∈ vs, a ∈ normalBits rs ∧ t rs a = true ∧ HasLine φ rs xs a)
    (hf : vs.length + 1 = 2^k) :
    ∀ a ∈ normalBits rs, t rs a = true → HasLine φ rs xs a → a ∈ vs := by
  intro a ha hat hal
  refine Classical.byContradiction fun hnot => ?_
  -- Ein fehlender Faktor ergäbe eine zu lange duplikatfreie Liste.
  have hv' : ∀ c ∈ a :: vs,
      c ∈ normalBits rs ∧ t rs c = true ∧ HasLine φ rs xs c := by
    intro c hc
    rcases List.mem_cons.mp hc with h | h
    · rw [h]
      exact ⟨ha,hat,hal⟩
    · exact hv c h
  have hlen : (a :: vs).length + 1 ≤ 2^k :=
    layer_line_bound hg hh hpos hφ hk hp hr (List.nodup_cons.mpr ⟨hnot,hn⟩) hv'
  rw [List.length_cons,hf] at hlen
  exact Nat.not_succ_le_self _ hlen

end Gruppen2048.PC
