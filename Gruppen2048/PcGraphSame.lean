module

public import Gruppen2048.PcGraphMove
public import Gruppen2048.PcGraphRows
public import Gruppen2048.PcFrameSame

/-!
# Graphen derselben Gruppe

Jeder Zug der markierten Elterngruppe wirke linear auf den Parametern der
Graphen, und diese Wirkung permutiere eine Familie `A` linearer Abbildungen.
Beschreiben dann zwei Parameter dieselbe Gruppe, so stimmen die Werte der
Familie auf ihnen bis auf eine Permutation der Indizes überein. Damit trennt
jede Invariante, die nur von der ungeordneten Familie der Werte abhängt, die
Isomorphieklassen der letzten Schicht.
-/

@[expose] public section

namespace Gruppen2048.PC.Graph

open Gruppen2048.Binary Plane

/-- Jeder Zug aus `gs` wirkt durch eine lineare Abbildung auf die Parameter der
Graphen, und die Komposition mit ihr permutiert die Familie `A`. -/
def Steps {I : Type} (rs : Code) (bs : List ℕ) (gs : Mark.Moves)
    (A : I → Vec 16 →ₗ[F] Vec 16) : Prop :=
  ∀ g ∈ gs, ∃ T : Vec 16 →ₗ[F] Vec 16, Lift rs bs g T ∧
    ∃ σ : Equiv.Perm I, ∀ i, (A i).comp T = A (σ i)

/-- Entlang erreichbarer Präsentationen lässt sich ein Parameter mitführen:
Die Familie `A` nimmt auf dem neuen Parameter bis auf eine Permutation dieselben
Werte an, und die Teilsummen seiner Zeilen beschreiben Faktoren bezüglich der
neuen Präsentation. -/
theorem Steps.propagate {I : Type} {rs : Code} {bs : List ℕ} {gs : Mark.Moves}
    {A : I → Vec 16 →ₗ[F] Vec 16}
    (hs : Steps rs bs gs A) (hlen : bs.length = 8)
    {G H : Type} [Group G] [Group H] {φ : G →* H} {xs ys : List H} {q : Param}
    (hy : Mark.Reach gs xs ys) (hp : Presents rs xs)
    (hl : ∀ a ∈ (combos (rowBits bs q.val)).tail, HasLine φ rs xs a) :
    ∃ s : Param, (∃ σ : Equiv.Perm I, ∀ i, A i s.val = A (σ i) q.val) ∧
      Presents rs ys ∧
        ∀ a ∈ (combos (rowBits bs s.val)).tail, HasLine φ rs ys a := by
  induction hy with
  | refl => exact ⟨q, ⟨Equiv.refl I, fun _ => rfl⟩, hp, hl⟩
  | @step zs g _ hg ih =>
    obtain ⟨s, ⟨σ, hσ⟩, hz, hline⟩ := ih
    obtain ⟨T, hT, τ, hτ⟩ := hs g hg
    -- Die homogenisierende Koordinate bleibt fest, das Bild ist ein Parameter.
    have hfix : ∀ x, T x 15 = x 15 := hT.1
    have hs20 : s.val 15 ≠ 0 := s.property
    have h20 : T s.val 15 ≠ 0 := fun h => hs20 ((hfix s.val).symm.trans h)
    obtain ⟨r, er⟩ : ∃ r : Param, r.val = T s.val := ⟨⟨T s.val, h20⟩, rfl⟩
    refine ⟨r, ⟨Equiv.trans τ σ, fun i => ?_⟩, hT.presents hz,
      hT.lines hlen hz er hline⟩
    -- Der neue Zug permutiert die Familie durch `τ`, die bisherige Kette durch `σ`.
    have h1 := DFunLike.congr_fun (hτ i) s.val
    rw [LinearMap.comp_apply] at h1
    rw [er]
    exact h1.trans (hσ (τ i))

/-- Beschreiben zwei Parameter dieselbe Gruppe, so stimmen die Werte der Familie
`A` auf ihnen bis auf eine Permutation der Indizes überein. -/
theorem Steps.same {I : Type} {rs : Code} {bs p : List ℕ} {gs : Mark.Moves}
    {A : I → Vec 16 →ₗ[F] Vec 16} {t : Code → ℕ → Bool}
    (hs : Steps rs bs gs A) (hc : GraphData bs (viable rs t))
    (hm : Mark.Marked p rs gs) (hr : Ready p t rs) (hpos : 0 < p.length)
    {G : Type} [Group G] [Finite G] {q r : Param} (hg : HasShape G (p ++ [5]))
    (hq : HasBasis p 5 G (rs,rowBits bs q.val))
    (hr' : HasBasis p 5 G (rs,rowBits bs r.val)) :
    ∃ σ : Equiv.Perm I, ∀ i, A i q.val = A (σ i) r.val := by
  obtain ⟨H, _, hh, xs, hp⟩ := hm.sound
  -- Beide Graphen liefern eine Projektion auf dieselbe markierte Elterngruppe.
  obtain ⟨φ, hφ, hkφ, hb⟩ := hq.factors hp hh hpos hr hg (hc.good q)
  obtain ⟨χ, hχ, hkχ, hd⟩ := hr'.factors hp hh hpos hr hg (hc.good r)
  -- Die Projektionen unterscheiden sich nur um einen Wechsel der Präsentation.
  obtain ⟨ys, hy, he⟩ :=
    (hg.layer_unmarked_iff hg hh hpos χ hχ hkχ φ hφ hkφ hp hr).mp
      ⟨MulEquiv.refl G⟩
  have hstart : ∀ a ∈ (combos (rowBits bs q.val)).tail, HasLine φ rs xs a := by
    intro a ha
    have hv := (hc.good q).admissible ha
    exact (hb a hv.1 hv.2).mpr ha
  -- Der Parameter `q` wird entlang der Züge zu einem Parameter `s` mitgeführt.
  obtain ⟨s, ⟨σ, hσ⟩, _, hl⟩ := hs.propagate hc.len (hm.full hp hy) hp hstart
  -- Alle Teilsummen der Zeilen von `s` sind Teilsummen der Zeilen von `r`.
  have hsub : ∀ a ∈ (combos (rowBits bs s.val)).tail,
      a ∈ (combos (rowBits bs r.val)).tail := by
    intro a ha
    have hv := (hc.good s).admissible ha
    exact (hd a hv.1 hv.2).mp ((he a hv.1 hv.2).mpr (hl a ha))
  -- Ein Graph ist durch seine Teilsummen bestimmt, also gilt `s = r`.
  have hsr : s = r := hc.eq_of_subset hsub
  rw [hsr] at hσ
  -- Die inverse Permutation liefert die behauptete Richtung.
  refine ⟨σ.symm, fun i => ?_⟩
  have h1 := hσ (σ.symm i)
  rw [Equiv.apply_symm_apply] at h1
  exact h1.symm

end Gruppen2048.PC.Graph
