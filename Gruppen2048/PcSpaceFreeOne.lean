module

public import Gruppen2048.PcSpaceFreeTwo
import Mathlib.Tactic.FinCases

/-!
# Die freie innere Summe in Dimension eins

In Dimension eins gibt es nur den identischen Basiswechsel. Die freie innere
Summe zählt daher die Fixvektoren von `g`, die nicht im verbotenen Raum `K`
liegen.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

/-- Eine einzelne Spalte ist genau dann unabhängig modulo `K`, wenn sie nicht
in `K` liegt. -/
theorem avoids_single {d : ℕ} (K : Plane d) (v : Fin 1 → Vec d) :
    Avoids K (ofColumns v) ↔ v 0 ∉ K := by
  have hn (i : Fin 1) : (unit i : Vec 1) ≠ 0 := by
    intro he
    have := congrFun he i
    simp [unit] at this
  constructor
  · intro h h0
    exact hn 0 (h (unit 0) (by rwa [ofColumns_unit]))
  · intro h0 x hx
    -- Über dem Körper mit zwei Elementen gibt es nur zwei Koeffizienten.
    have binary (a : F) : a = 0 ∨ a = 1 := by revert a; decide
    rw [ofColumns_apply, Fin.sum_univ_one] at hx
    rcases binary (x 0) with e0 | e0
    · funext i
      fin_cases i
      exact e0
    · simp only [e0, one_smul] at hx
      exact (h0 hx).elim

/-- Der freie Beitrag der Identität in Dimension eins zählt die Fixvektoren
außerhalb von `K`. -/
theorem freeTerm_single_id {d : ℕ} (K : Plane d) (g : BasisChange d) :
    freeTerm K g (decode 1 [1]) = singles (fun x => g x = x ∧ x ∉ K) := by
  have he := (decode_encodes (by decide +kernel : GoodMatrix 1 [1])).2.2
  -- Das Bild des einzigen Einheitsvektors
  have e0 : decode 1 [1] (unit 0) = ![1] := by
    rw [he]
    funext j
    fin_cases j; rfl
  rw [freeTerm_coords]
  refine Eq.trans ?_ (single_card (fun x => g x = x ∧ x ∉ K))
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight (fun v => ?_)
  -- Das Gleichungssystem besteht nur aus der Fixpunktgleichung.
  have hh : (∀ i : Fin 1, g (v i) = ∑ j, (decode 1 [1] (unit i)) j • v j) ↔
      g (v 0) = v 0 := by
    simp [Fin.forall_fin_succ, e0]
  exact ⟨fun h => ⟨hh.mp h.2, (avoids_single K v).mp h.1⟩,
    fun h => ⟨(avoids_single K v).mpr h.2, hh.mpr h.1⟩⟩

/-- Die Fixvektoren von `g` zerfallen in die Fixvektoren innerhalb und
außerhalb von `K`. -/
theorem solutions_split_single {d : ℕ} (K : Plane d) (g : BasisChange d) :
    solutions g [true] =
      singles (fun x => g x = x ∧ x ∈ K) + singles (fun x => g x = x ∧ x ∉ K) :=
  (singles_id g).symm.trans
    (freePair_singles_split (fun x => g x = x) (fun x => x ∈ K))

/-- Auswertung der freien inneren Summe für `k = 1`: die Zahl aller Fixvektoren
abzüglich der Zahl der Fixvektoren in `K`. -/
theorem freeInner_one {d : ℕ} (K : Plane d) (g : BasisChange d) :
    freeInner K g 1 = solutions g [true] - singles (fun x => g x = x ∧ x ∈ K) := by
  have hs := solutions_split_single K g
  -- Es gibt nur einen Klassenvertreter, und dieser hat das Gewicht eins.
  rw [freeInner_reps K g reps1]
  simp only [representatives, matrices1, weights1, List.zip_cons_cons, List.zip_nil_left,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul,
    freeTerm_single_id]
  omega

end Gruppen2048.Binary.Space
