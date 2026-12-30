module

public import Gruppen2048.CubicKernelSum
public import Gruppen2048.CubicReps

/-! Die äußere Summe läuft über die Konjugationsklassen von GL(d,2).
Für jedes feste Paar aus dualem Parameter und Tensor werden nur
Lösungsdimensionen und die Unterräume eines höchstens fünfdimensionalen
Quellraums benötigt. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

namespace Interval

noncomputable def smallReps : (k : ℕ) → List (First k × ℕ)
  | 1 => representatives 1 matrices1 weights1
  | 2 => representatives 2 matrices2 weights2
  | 3 => representatives 3 matrices3 weights3
  | 4 => representatives 4 matrices4 weights4
  | 5 => representatives 5 matrices5 weights5
  | _ => []

theorem smallReps_ok {k : ℕ} (hk : k ≠ 0) (h : k ≤ 5) : ClassList (smallReps k) := by
  have hh : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl
  · exact reps1
  · exact reps2
  · exact reps3
  · exact reps4
  · exact reps5

variable {V : Type} [AddCommGroup V] [Module F V] [Module.Finite F V] {k : ℕ}

noncomputable def monoRanks (f : V →ₗ[F] V) (xs : List (First k × ℕ)) :=
  (xs.map (fun x => x.2 * descendKer (nullity f x.1) (k+1) ⊥)).sum

theorem monoSum_eq_ranks (f : V →ₗ[F] V) (xs : List (First k × ℕ)) :
    monoSum f xs = monoRanks f xs := by
  unfold monoSum monoRanks
  simp only [monos_rank]

end Interval

namespace Intrinsic

open Gruppen2048.Binary.Third.Interval

variable {d e : ℕ} {P : First d}

noncomputable def Index.value (i : Index P e) : ℕ :=
  if i.gap = 0 then 1 else monoRanks i.operator (smallReps i.gap) / frames i.gap i.gap

theorem Index.space_value (i : Index P e) (h : e ≤ 6) : Nat.card i.Spaces = i.value := by
  unfold value
  by_cases hz : i.gap = 0
  · rw [ite_eq_left hz]
    exact i.gap_zero hz
  · have hg := i.gap_lt
    rw [ite_eq_right hz,i.space_weighted (smallReps_ok hz (by omega)),monoSum_eq_ranks]

noncomputable def fixedSum (e : ℕ) (P : First d) :=
  let := Fintype.ofFinite (Index P e)
  ∑ i : Index P e, i.value

theorem contribution_ranks (e : ℕ) (P : First d) (h : e ≤ 6) :
    contribution e P = fixedSum e P := by
  rw [contribution_sum]
  unfold indexSum fixedSum
  exact Finset.sum_congr rfl fun i _ => i.space_value h

noncomputable def formula (e : ℕ) (xs : List (First d × ℕ)) : ℕ :=
  (xs.map (fun x => x.2 * fixedSum e x.1)).sum / frames d d

theorem profile_formula (hs : d+e+1 = 11) (hd : 4 ≤ d) (he : 0 < e)
    {xs : List (First d × ℕ)} (hx : ClassList xs) :
    profileCount [d,e,1] = formula e xs := by
  rw [profile_weighted hs (by omega) he hx]
  unfold weighted formula
  simp only [fun P : First d => contribution_ranks e P (by omega)]

theorem formula461 :
    profileCount [4,6,1] = formula 6 (representatives 4 matrices4 weights4) :=
  profile_formula (by decide) (by decide) (by decide) reps4

theorem formula551 :
    profileCount [5,5,1] = formula 5 (representatives 5 matrices5 weights5) :=
  profile_formula (by decide) (by decide) (by decide) reps5

theorem formula641 :
    profileCount [6,4,1] = formula 4 (representatives 6 matrices6 weights6) :=
  profile_formula (by decide) (by decide) (by decide) reps6

theorem formula731 :
    profileCount [7,3,1] = formula 3 (representatives 7 matrices7 weights7) :=
  profile_formula (by decide) (by decide) (by decide) reps7

theorem formula821 :
    profileCount [8,2,1] = formula 2 (representatives 8 matrices8 weights8) :=
  profile_formula (by decide) (by decide) (by decide) reps8

end Intrinsic

end Gruppen2048.Binary.Third
