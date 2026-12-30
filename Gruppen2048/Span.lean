module

public import Gruppen2048.Forms
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Koeffizienten und Bild der quadratischen Abbildung

Die Werte auf den Einheitsvektoren liefern die Diagonalkoeffizienten.
Für i < j bleibt nach Abzug der beiden Diagonalwerte vom Wert auf eᵢ + eⱼ
genau der Koeffizient zum Paar (i,j). Damit liegen alle Spalten der
Koeffizientenmatrix in der von den Werten erzeugten additiven Untergruppe.
-/

@[expose] public section

namespace Gruppen2048.Binary

variable {d k : ℕ}

private def unitVec (i : Fin d) : Vec d := fun j ↦ if i = j then 1 else 0

private theorem cross_unit_le (s : Family d k) (i j : Fin d) (h : i ≤ j) :
    cross s (unitVec i) (unitVec j) = coeff s ⟨(i, j), h⟩ := by
  rw [cross, Fintype.sum_eq_single (⟨(i, j), h⟩ : Pair d)]
  · simp [unitVec]
  · intro p hp
    by_cases hi : i = p.val.1
    · have hj : j ≠ p.val.2 := fun hj ↦ hp (Subtype.ext (Prod.ext hi.symm hj.symm))
      simp [unitVec, hj]
    · simp [unitVec, hi]

private theorem cross_unit_gt (s : Family d k) (i j : Fin d) (h : j < i) :
    cross s (unitVec i) (unitVec j) = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  by_cases hi : i = p.val.1
  · have hj : j ≠ p.val.2 := by
      intro hj
      exact h.not_ge (by rw [hi, hj]; exact p.property)
    simp [unitVec, hj]
  · simp [unitVec, hi]

private theorem quad_sum_expansion (s : Family d k) (x y : Vec d) :
    quad s (x + y) = (quad s x + cross s x y) + (cross s y x + quad s y) := by
  simp only [quad, cross, Pi.add_apply, add_mul, mul_add, add_smul, Finset.sum_add_distrib]
  exact add_add_add_comm _ _ _ _

/-- Rekonstruktion einer Spalte aus höchstens drei Funktionswerten. -/
private def recover (f : Vec d → Vec k) (p : Pair d) : Vec k :=
  let i := p.val.1
  let j := p.val.2
  if i = j then f (unitVec i)
  else f (unitVec i + unitVec j) - f (unitVec j) - f (unitVec i)

private theorem recover_quad (s : Family d k) (p : Pair d) :
    recover (quad s) p = coeff s p := by
  rcases p with ⟨⟨i, j⟩, hij⟩
  dsimp only [recover]
  split
  · subst j
    exact cross_unit_le s i i le_rfl
  · next hne =>
      rw [quad_sum_expansion, cross_unit_le s i j hij,
        cross_unit_gt s j i (lt_of_le_of_ne hij hne), zero_add,
        add_sub_cancel_right, add_sub_cancel_left]

/-- Keine zwei verschiedenen Koeffizientenfamilien definieren dieselbe
quadratische Abbildung. -/
theorem quad_injective : Function.Injective (quad (d := d) (k := k)) := by
  intro s t h
  apply Subtype.ext
  funext i p
  have hc : coeff s p = coeff t p := by rw [← recover_quad, ← recover_quad, h]
  exact congrFun hc i

private theorem coeff_mem (s : Family d k) (p : Pair d) :
    coeff s p ∈ AddSubgroup.closure (Set.range (quad s)) := by
  let K := AddSubgroup.closure (Set.range (quad s))
  have h (x : Vec d) : quad s x ∈ K := AddSubgroup.subset_closure ⟨x, rfl⟩
  rw [← recover_quad]
  dsimp only [recover]
  split
  · exact h _
  · exact K.sub_mem (K.sub_mem (h _) (h _)) (h _)

/-- Die lineare Unabhängigkeit der Zeilen macht die Matrixabbildung
surjektiv. Über ZMod 2 ist die additive Hülle unter Skalarmultiplikation
abgeschlossen, also enthält sie jede Linearkombination der Spalten. -/
theorem quad_span (s : Family d k) : AddSubgroup.closure (Set.range (quad s)) = ⊤ := by
  let M : Matrix (Fin k) (Pair d) F := Matrix.of s.val
  have hrow : LinearIndependent F M.row := s.property
  apply (AddSubgroup.eq_top_iff' _).mpr
  intro y
  obtain ⟨v, rfl⟩ := hrow.mulVec_surjective y
  rw [Matrix.mulVec_eq_sum]
  apply AddSubgroup.sum_mem
  intro p _
  rw [op_smul_eq_smul]
  exact ZMod.smul_mem (coeff_mem s p) (v p)

end Gruppen2048.Binary
