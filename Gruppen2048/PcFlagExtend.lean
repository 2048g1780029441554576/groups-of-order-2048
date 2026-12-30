module

public import Gruppen2048.PcFlagChoice
public import Gruppen2048.PcLayerFactorBound

/-!
# Fortsetzung einer Linie zu einer Maskenbasis

Ist zu einer Gruppe mit letzter Schicht vom Rang zwei eine einzige Linie
des Maskenraums bekannt, so lässt sich diese Linie zu einer Basis aus der
Liste `flagRows` ergänzen. Dazu wird der gesamte Maskenraum über der fest
gewählten Projektion realisiert. Die bekannte Linie liegt wegen der
Vollständigkeit der Linienliste in diesem Raum.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Der einzige Eintrag einer einelementigen Liste ist eine nichtleere Teilsumme. -/
theorem mem_tail_combos_single (v : ℕ) : v ∈ (combos [v]).tail := by
  have h := maskLines_basis_mem ([v].get) ⟨0, by simp⟩
  rw [maskLines_get] at h
  exact h

/-- Über jeder festen Projektion auf die markierte Elterngruppe gibt es einen
Maskenraum ohne Null, dessen Linien genau die zulässigen Masken sind, die als
eindimensionale Faktoren auftreten. -/
theorem HasShape.exists_line_space {G H : Type} [Group G] [Finite G] [Group H]
    {p : List ℕ} {k : ℕ} {rs : Code} {xs : List H} {t : Code → ℕ → Bool}
    (hg : HasShape G (p ++ [k])) (hh : HasShape H p) (hpos : 0 < p.length)
    (φ : G →* H) (hφ : Function.Surjective φ) (hk : Nat.card φ.ker = 2^k)
    (hp : Presents rs xs) (hr : Ready p t rs) :
    ∃ d : Fin k → ℕ, 0 ∉ maskLines d ∧
      (∀ a ∈ maskLines d, a ∈ viable rs t ∧ HasLine φ rs xs a) ∧
      ∀ a ∈ viable rs t, HasLine φ rs xs a → a ∈ maskLines d := by
  have : Finite H := hp.finite
  -- Das Maskenmodell der Erweiterung über der festen Projektion.
  obtain ⟨d,hn,_,K,_,_,ψ,e,he,hd⟩ := hg.realized_masks hh φ hφ hk hp hr
  have ht := List.all_eq_true.mp ((hd.shape_iff hp hh hr).mp (hg.iso e))
  have hz : 0 ∉ maskLines d := fun h0 => Bool.false_ne_true
    ((test_zero hp hh hr hpos).symm.trans (ht 0 h0))
  -- Der Isomorphismus auf das Modell ist mit den Projektionen verträglich.
  have hcomp : ψ.comp e.toMonoidHom = φ := by
    refine MonoidHom.ext fun x => ?_
    exact he x
  -- Alle Linien des Modells sind damit auch Faktoren von `G`.
  have hline : ∀ a ∈ maskLines d, HasLine (ψ.comp e.toMonoidHom) rs xs a := by
    intro a ha
    have hla : HasLine ψ rs xs a := (hd.line hp hr.1 hn ha).2
    exact hla.precomp e.toMonoidHom (fun _ => rfl)
  rw [hcomp] at hline
  have hnormal : ∀ a ∈ maskLines d, a ∈ normalBits rs :=
    fun a ha => (hd.line hp hr.1 hn ha).1
  refine ⟨d,hz,fun a ha => ⟨?_,hline a ha⟩,fun a ha hla => ?_⟩
  · exact List.mem_filter.mpr ⟨hnormal a ha,ht a ha⟩
  · -- Die Linienliste hat bereits die größtmögliche Länge und ist vollständig.
    have hat : a ∈ normalBits rs ∧ t rs a = true := List.mem_filter.mp ha
    exact layer_line_exhaust hg hh hpos hφ hk hp hr (maskLines_nodup hz)
      (fun b hb => ⟨hnormal b hb,ht b hb,hline b hb⟩) (maskLines_length d)
      a hat.1 hat.2 hla

/-- Eine einzelne zulässige Linie einer Gruppe mit letzter Schicht vom Rang
zwei lässt sich zu einer Basis aus der zugehörigen Fahnenliste ergänzen. -/
theorem HasBasis.extendFlag {G : Type} [Group G] [Finite G] {p : List ℕ}
    {rs : Code} {t : Code → ℕ → Bool} {v : ℕ}
    (h : HasBasis p 2 G (rs,[v])) (hg : HasShape G (p ++ [2]))
    (hpos : 0 < p.length) (hr : Ready p t rs) (hv : v ∈ viable rs t) :
    ∃ bs ∈ flagRows (viable rs t) v, HasBasis p 2 G (rs,bs) := by
  obtain ⟨H,_,hh,φ,xs,hφ,hk,hp,hl⟩ := h
  have hp' : Presents rs xs := hp
  have hlv : HasLine φ rs xs v := hl v (mem_tail_combos_single v)
  obtain ⟨d,hz,hd,hfull⟩ := hg.exists_line_space hh hpos φ hφ hk hp' hr
  -- Die vorgegebene Linie liegt im Maskenraum und wird dort ergänzt.
  obtain ⟨bs,hbs,hsub⟩ := chooseFlag hz (hfull v hv hlv) (fun b hb => (hd b hb).1)
  exact ⟨bs,hbs,H,inferInstance,hh,φ,xs,hφ,hk,hp',
    fun a ha => (hd a (hsub a ha)).2⟩

end Gruppen2048.PC
