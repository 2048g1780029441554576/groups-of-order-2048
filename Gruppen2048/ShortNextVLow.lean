module
public import Gruppen2048.ShortNextZero

@[expose] public section
namespace Gruppen2048.PC.ShortNextV
open Mark Mark.Slope

set_option maxRecDepth 65536

private theorem sumLow {m z : ℕ} (vs : List ℕ)
    (h : ∀ a ∈ vs, a &&& m = 0 ∨ a &&& m = z) :
    ∀ x ∈ combos vs, x &&& m = 0 ∨ x &&& m = z := by
  induction vs with
  | nil =>
    intro x hx
    have e : x = 0 := by simpa [combos] using hx
    simp [e]
  | cons a vs ih =>
    have ha := h a List.mem_cons_self
    have ht := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    intro x hx
    rw [combos] at hx
    rcases List.mem_append.mp hx with hc | hc
    · exact ht x hc
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hc
      rw [Plane.growth_xor_and]
      rcases ha with ha | ha <;> rcases ht y hy with he | he <;> simp [ha, he]

/-- Höchstens ein von null verschiedener Schnitt der Erzeuger mit der
Wachstumsmaske schließt jede Erweiterung um zwei Dimensionen aus. -/
theorem lowRank {rs : Code} {n k z : ℕ} (hb : Bounded rs) (hl : rs.length = n + k)
    (ht : (List.range k).all (fun j => directTerminal rs (n+j)) = true)
    (he : (reducedAxes rs).all (fun v =>
      (v &&& layerMask n k rs) == 0 || (v &&& layerMask n k rs) == z) = true) :
    planeBases (viable rs (growsLayer n k)) = [] := by
  rw [fastLayer_of_check hb hl ht rfl]
  rw [reducedAxes_eq] at he
  simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at he
  have one : ∀ a ∈ viable rs (fastLayer n k), a &&& layerMask n k rs = z ∧ z ≠ 0 := by
    intro a ha
    obtain ⟨hh,hg⟩ := List.mem_filter.mp ha
    have hne : a &&& layerMask n k rs ≠ 0 := by simpa [fastLayer] using hg
    have hz := (sumLow _ he a (Plane.mem_combos_normalCols hh)).resolve_left hne
    exact ⟨hz,hz ▸ hne⟩
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro b h
  obtain ⟨x,hx,y,hy,_,_,hxy,_⟩ := mem_planeBases.mp h
  have heq := (one _ hxy).1
  rw [Plane.growth_xor_and, (one _ hx).1, (one _ hy).1, Nat.xor_self] at heq
  exact (one _ hx).2 heq.symm

#print axioms lowRank
end Gruppen2048.PC.ShortNextV
