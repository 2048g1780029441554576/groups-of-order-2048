module

public import Gruppen2048.PcSpaceAxisCheck

/-! Berechnung der Anteile zu einem Schnitt der Dimension eins.
Die gefilterte Matrixliste beschreibt genau die Stabilisatorwirkung. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {A : Type} [Group A] [Finite A] {n e : ℕ} {ms : List (List ℕ)}

def axisContribution (e : ℕ) (ms : List (List ℕ)) (s : Axis) :=
  let fixed := ms.filter (fixesAxis s)
  listRanks (e+1) 3 (fixed.map (s.cut e)) - listRanks e 2 (fixed.map (cutPlane e))

def planeCount (e : ℕ) (ms : List (List ℕ)) (xs : List Axis) :=
  listRanks (e+2) 4 ms - listRanks e 2 (ms.map (cutPlane e)) -
    (xs.map (axisContribution e ms)).sum

theorem pointTerm_eq (ρ : A →* BasisChange (e+2)) (hp : Preserves ρ (dropTwo e).ker)
    (t : Fin n → A) (ht : Uniform t) (hl : ms.length = n)
    (he : ∀ i, Encodes (ρ (t i)) ms[i.val]!) (s : Axis) :
    pointTerm ρ (dropTwo e).ker 4 (s.point e) = axisContribution e ms s := by
  let f := s.point e
  let H := pointGroup ρ f
  let τ := onPoint ρ f
  have hf : ∀ i : Fin n, t i ∈ H ↔ fixesAxis s ms[i.val]! = true := by
    intro i
    exact (s.action_iff s (he i)).trans beq_iff_eq.symm
  have hpres : ∀ a x, x ∈ (s.project e).ker → τ a x ∈ (s.project e).ker := by
    intro a x hx
    rcases (s.project_ker x).mp hx with rfl | rfl
    · rw [map_zero]
      exact Submodule.zero_mem _
    · rw [show τ a (s.point e) = s.point e from point_fixes ρ f a]
      exact s.point_mem e
  obtain ⟨σ,hσ⟩ := descends τ (s.project e) (s.project_surjective e) hpres
  obtain ⟨ψ,hψ⟩ := descends τ (dropTwo e) (dropTwo_surjective e)
    (fun a x => (hp a.val x).mp)
  have hc := containing_rank τ σ (s.project e) (s.project_surjective e) hσ 2
  rw [s.project_rank] at hc
  have ha := containing_rank τ ψ (dropTwo e) (dropTwo_surjective e) hψ 1
  rw [dropTwo_rank] at ha
  have hfe (i : {i : Fin n // t i ∈ H}) :
      Encodes (τ (subtable H t i)) ms[i.val.val]! := he i.val
  have hσe (i : {i : Fin n // t i ∈ H}) :=
    s.encodes_cut (hfe i) (hσ (subtable H t i))
  have hψe (i : {i : Fin n // t i ∈ H}) :=
    encodes_cutPlane (hfe i) (hψ (subtable H t i))
  have heq : number τ (fun U => rankOf U = 4 ∧ f ∈ U) = allOrbits σ 3 - allOrbits σ 2 :=
    (number_congr τ (P := fun U => rankOf U = 4 ∧ f ∈ U)
      (R := fun U => rankOf U = 4 ∧ (s.project e).ker ≤ U)
      (fun U => and_congr_right (fun _ => (s.ker_le U).symm))).trans hc
  change number τ (fun U => rankOf U = 4 ∧ f ∈ U) -
    number τ (fun U => rankOf U = 4 ∧ (dropTwo e).ker ≤ U) = _
  change number τ (fun U => rankOf U = 4 ∧ (dropTwo e).ker ≤ U) =
    allOrbits ψ 2 - allOrbits ψ 1 at ha
  rw [heq,ha, ht.filtered hl H _ hf σ _ hσe (k := 3) (by decide) (by decide),
    ht.filtered hl H _ hf σ _ hσe (k := 2) (by decide) (by decide),
    ht.filtered hl H _ hf ψ _ hψe (k := 2) (by decide) (by decide),
    ht.filtered hl H _ hf ψ _ hψe (k := 1) (by decide) (by decide)]
  rfl

end Gruppen2048.Binary.Space
