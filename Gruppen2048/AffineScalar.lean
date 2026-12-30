module

public import Gruppen2048.AffinePlane
public import Gruppen2048.AffineDistinct

/-!
# Anzahl der affinen Bahnen in allen positiven Dimensionen

Bei verschwindender gemeinsamer Polarform existieren 3, 6 oder 7 Typen,
je nachdem, ob die Dimension des Schnitts 0, 1 oder mindestens 2 ist.
Andernfalls spaltet man eine hyperbolische Ebene ab und reduziert die
Dimension um zwei. Das Radikal trennt diese beiden Fälle. Die beiden
weiteren Invarianten unterscheiden sämtliche Reste nach der Abspaltung.
-/

@[expose] public section

namespace Gruppen2048.Binary.AffineScalar

variable {n : ℕ}

namespace Sheets

private theorem rad_lt (p : Sheets (Vec (n+2))) (hp : p.Flat) (r : Sheets (Vec n)) :
    ¬ Same p r.extend := by
  intro h
  have he := h.1
  rw [extend_rad_card, Nat.card_congr (Equiv.subtypeUnivEquiv (p := p.Rad) hp)] at he
  have hl : Nat.card {x // r.Rad x} ≤ Nat.card (Vec n) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  rw [← he] at hl
  simp only [Vec, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    F, ZMod.card] at hl
  exact (Nat.not_le.mpr (Nat.pow_lt_pow_right (by decide : 1 < 2)
    (show n < n+2 by omega))) hl

private theorem small_flat (hn : n ≤ 1) (p : Sheets (Vec n)) : p.Flat := by
  intro x y
  have hh : ∀ i j : Fin n, i = j := by
    intro i j
    exact Fin.ext (by omega)
  by_cases hx : x = 0
  · rw [hx, B_zero_left]
  by_cases hy : y = 0
  · rw [hy, B_zero]
  have h (u : Vec n) (hu : u ≠ 0) (i : Fin n) : u i = 1 := by
    apply bit_one
    intro h0
    exact hu (funext fun j => by rw [hh j i]; exact h0)
  rw [show x = y from funext (fun i => (h x hx i).trans (h y hy i).symm), B_self]

theorem small_catalog (hn : n ≤ 1) : Nonempty (Catalog (Vec n) (Fin (flatCount n))) :=
  ⟨⟨flatRep, fun p => flatRep_cover p (small_flat hn p), flatRep_distinct⟩⟩

theorem next_catalog {I : Type} (C : Catalog (Vec n) I) :
    Nonempty (Catalog (Vec (n+2)) (Fin (flatCount (n+2)) ⊕ I)) := by
  obtain ⟨lift,hl⟩ := extend_in_vec n
  refine ⟨⟨Sum.elim flatRep (fun i => lift (C.reps i)), ?_, ?_⟩⟩
  · intro p
    by_cases h : p.Flat
    · obtain ⟨i,hi⟩ := flatRep_cover p h
      exact ⟨.inl i, hi⟩
    · obtain ⟨r,hr⟩ := split_plane p h
      obtain ⟨i,hi⟩ := C.covers r
      exact ⟨.inr i, hr.trans (hi.extend.trans (hl (C.reps i)).symm)⟩
  · rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (flatRep_distinct i j h)
    · exact (rad_lt _ (flatRep_flat i) _ (h.trans (hl (C.reps j)).same)).elim
    · exact (rad_lt _ (flatRep_flat j) _ (h.symm.trans (hl (C.reps i)).same)).elim
    · have h' := (hl (C.reps i)).same.symm.trans (h.trans (hl (C.reps j)).same)
      exact congrArg Sum.inr (C.distinct i j h'.of_extend)

end Sheets

/-- Der Parameter n ist die Dimension eines Schnitts, die Dimension des
ursprünglichen Raums beträgt n+1. -/
def count : ℕ → ℕ
  | 0 => 3
  | 1 => 6
  | n+2 => 7 + count n

private theorem catalog_exists (n : ℕ) :
    ∃ I : Type, Finite I ∧ Nat.card I = count n ∧ Nonempty (Sheets.Catalog (Vec n) I) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    exact ⟨Fin (Sheets.flatCount 0), inferInstance, Nat.card_fin _, Sheets.small_catalog (by decide)⟩
  | one =>
    exact ⟨Fin (Sheets.flatCount 1), inferInstance, Nat.card_fin _, Sheets.small_catalog (by decide)⟩
  | more n ih _ =>
    obtain ⟨I,hI,hi,⟨C⟩⟩ := ih
    refine ⟨Fin (Sheets.flatCount (n+2)) ⊕ I, inferInstance, ?_, Sheets.next_catalog C⟩
    rw [Nat.card_sum, Nat.card_fin, hi, count]
    simp [Sheets.flatCount]

theorem affine_count (n : ℕ) : Nat.card (Types (n+1)) = count n := by
  obtain ⟨I,_,hi,⟨C⟩⟩ := catalog_exists n
  exact C.card.trans hi

theorem affine0 : Nat.card (Types 0) = 0 := by
  have : IsEmpty (Types 0) := ⟨fun a => by
    obtain ⟨x,hx⟩ := onto a.out.nonzero 1
    rw [Subsingleton.elim x 0, map_zero] at hx
    exact zero_ne_one hx⟩
  simp

/-- Geschlossene Formel einschließlich Dimension null, mit natürlicher
Subtraktion und ganzzahliger Division. -/
theorem affine_formula (d : ℕ) : Nat.card (Types d) = (7*d - 1) / 2 := by
  cases d with
  | zero => exact affine0
  | succ n =>
    rw [affine_count]
    induction n using Nat.twoStepInduction with
    | zero => rfl
    | one => rfl
    | more n ih _ => rw [count]; omega

theorem affine1 : Nat.card (Types 1) = 3 := affine_count 0
theorem affine2 : Nat.card (Types 2) = 6 := affine_count 1
theorem affine3 : Nat.card (Types 3) = 10 := affine_count 2
theorem affine4 : Nat.card (Types 4) = 13 := affine_count 3
theorem affine5 : Nat.card (Types 5) = 17 := affine_count 4
theorem affine6 : Nat.card (Types 6) = 20 := affine_count 5
theorem affine7 : Nat.card (Types 7) = 24 := affine_count 6
theorem affine8 : Nat.card (Types 8) = 27 := affine_count 7

end Gruppen2048.Binary.AffineScalar
