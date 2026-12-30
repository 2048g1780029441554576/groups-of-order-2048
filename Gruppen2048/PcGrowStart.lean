module

public import Gruppen2048.PcGrowStep

/-!
# Start der Fahnenerweiterung mit einer abdeckenden Basisliste

Eine Liste, die alle Maskenräume vom Rang `j` abdeckt, liefert auch für
jede letzte Schicht vom Rang `k ≥ j` passende Teilbasen. Dazu wählt man im
vollen Maskenraum einen Teilraum vom Rang `j` und wendet die Abdeckung auf
diesen Teilraum an. Die schrittweise Erweiterung kann damit unmittelbar bei
Rang `j` beginnen.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Ein Maskenraum vom Rang `k` ohne Null enthält zu jedem `j ≤ k` eine Liste
der Länge `j`, deren nichtleere Teilsummen alle im Raum liegen. -/
theorem exists_partial_basis {k : ℕ} {d : Fin k → ℕ} (hz : 0 ∉ maskLines d)
    (j : ℕ) (hj : j ≤ k) :
    ∃ bs : List ℕ, bs.length = j ∧ ∀ a ∈ (combos bs).tail, a ∈ maskLines d := by
  induction j with
  | zero =>
    refine ⟨[], rfl, ?_⟩
    intro a ha
    -- Die leere Liste besitzt keine nichtleeren Teilsummen.
    have ha' : a ∈ ([] : List ℕ) := ha
    simp at ha'
  | succ j ih =>
    obtain ⟨bs, hl, hb⟩ := ih (Nat.le_of_succ_le hj)
    have hlt : bs.length < k := by omega
    -- Als zulässige Masken dienen hier die Linien des Raums selbst.
    obtain ⟨cs, hcs, hsub⟩ :=
      chooseGrowFlag (vs := maskLines d) hz (fun _ h => h) hb hlt
    unfold growFlag at hcs
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hcs
    refine ⟨x :: bs, ?_, hsub⟩
    rw [List.length_cons, hl]

/-- Eine abdeckende Liste guter Basen vom Rang `j` beschreibt Teilbasen aller
Gruppen, deren letzte Schicht mindestens den Rang `j` hat. -/
theorem FlagCoverAt.fromBasisCover {p : List ℕ} {t : Code → ℕ → Bool} {rs : Code}
    {k j : ℕ} {vs : List ℕ} {rows : List (List ℕ)}
    (h : BasisCover j vs rows) (hv : viable rs t = vs)
    (hw : ∀ bs ∈ rows, GoodBasis j vs bs) (hj : j ≤ k)
    (hpos : 0 < p.length) (hr : Ready p t rs) :
    FlagCoverAt p k rs rows := by
  intro G _ _ hg hq
  subst hv
  obtain ⟨xs, hp⟩ := hq
  have hp' : Presents rs xs := hp
  let φ := QuotientGroup.mk' (series G p.length)
  have hφ : Function.Surjective φ := QuotientGroup.mk'_surjective _
  have hk : Nat.card φ.ker = 2^k := by
    rw [show φ.ker = series G p.length from QuotientGroup.ker_mk' _]
    exact hg.last_layer.1
  -- Der volle Maskenraum über der Projektion auf den Elternquotienten.
  obtain ⟨d, hz, hd, _⟩ :=
    hg.exists_line_space hg.layer_parent hpos φ hφ hk hp' hr
  -- Ein Teilraum vom Rang `j`, zunächst als Liste.
  obtain ⟨cs, hl, hcs⟩ := exists_partial_basis hz j hj
  -- Derselbe Teilraum als Familie über `Fin j`.
  obtain ⟨e, he⟩ : ∃ e : Fin j → ℕ, maskLines e = (combos cs).tail :=
    ⟨fun i => cs.get (Fin.cast hl.symm i),
      BasisCover.maskLines_eq_tail hl (fun _ => rfl)⟩
  have hed : ∀ x ∈ maskLines e, x ∈ maskLines d := by
    intro x hx
    rw [he] at hx
    exact hcs x hx
  -- Die Abdeckung liefert eine Basis innerhalb des Teilraums.
  obtain ⟨bs, hm, hs⟩ := h e (fun h0 => hz (hed 0 h0))
    (fun x hx => (hd x (hed x hx)).1)
  have hzero : 0 ∉ (combos bs).tail :=
    (hw bs hm).zero_not_mem hp' hg.layer_parent hpos hr
  have hsub : ∀ x ∈ (combos bs).tail, x ∈ maskLines e :=
    BasisCover.tail_subset_maskLines hs hzero
  -- Alle Teilsummen der Basis liegen im vollen Raum und sind Faktoren von `G`.
  exact ⟨bs, hm, G ⧸ series G p.length, inferInstance, hg.layer_parent, φ, xs,
    hφ, hk, hp', fun a ha => (hd a (hed a (hsub a ha))).2⟩

/-- Eine Abdeckung durch Teilbasen bleibt erhalten, wenn alle ihre Zeilen auf
Zielzeilen gebracht werden. -/
theorem FlagCoverAt.mapTargets {p : List ℕ} {rs : Code} {k : ℕ}
    {src dst : List (List ℕ)} (h : FlagCoverAt p k rs src)
    (ht : FlagTargets rs src dst) : FlagCoverAt p k rs dst := by
  intro G _ _ hg hq
  obtain ⟨bs, hm, hb⟩ := h hg hq
  exact ht hm hb

end Gruppen2048.PC
