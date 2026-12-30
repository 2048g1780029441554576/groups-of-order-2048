module

public import Gruppen2048.CubicPairing

/-! Gebündelte Rückwärtssubstitution auf dem Verband der möglichen Kerne.
Für eine endliche Familie von Operatoren werden zuerst die Gewichte
`2 ^ nullity` summiert; die Subtraktion über die größeren Kerne erfolgt
danach nur ein einziges Mal. Da die Subtraktion in `ℕ` im Allgemeinen nicht
mit Summen vertauscht, beruht der Beweis auf der exakten Identität
`Gewicht B = ∑ C ≥ B, Anzahl C`, die unter Summation erhalten bleibt. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Interval

variable {k : ℕ}

open scoped Classical in
/-- Rückwärtssubstitution mit beliebigen Gewichten anstelle von `2 ^ n B`. -/
noncomputable def subtractKer (weights : KernelSpace k → ℕ) : ℕ → KernelSpace k → ℕ
  | 0, _ => 0
  | m+1, B =>
    let := Fintype.ofFinite (KernelSpace k)
    weights B - ∑ C : KernelSpace k, if B < C then subtractKer weights m C else 0

open scoped Classical in
/-- Allgemeine Umkehrformel: Sind die Gewichte die oberen Summen von `counts`,
so liefert die Rückwärtssubstitution bei genügend Schritten genau `counts`. -/
theorem subtractKer_eq (weights counts : KernelSpace k → ℕ)
    (hupper : ∀ [Fintype (KernelSpace k)] (B : KernelSpace k),
      weights B = ∑ C : KernelSpace k, if B ≤ C then counts C else 0)
    (m : ℕ) (B : KernelSpace k) (hB : k < m + Module.finrank F B) :
    subtractKer weights m B = counts B := by
  classical
  let := Fintype.ofFinite (KernelSpace k)
  induction m generalizing B with
  | zero =>
    -- Ohne verbleibende Schritte müsste `B` eine zu große Dimension haben.
    have hd := Submodule.finrank_le B
    rw [finrank_vec_frames] at hd
    omega
  | succ m ih =>
    -- Der Summand `C = B` wird als eigene Summe geschrieben.
    have hs : (∑ C : KernelSpace k, if C = B then counts C else 0) = counts B := by
      refine (Finset.sum_eq_single B ?_ ?_).trans ?_
      · intro C _ hC
        simp [hC]
      · intro hn
        exact absurd (Finset.mem_univ B) hn
      · simp
    -- Exakte Zerlegung der oberen Summe in `B` und die echt größeren Kerne.
    have key : (∑ C : KernelSpace k, if B ≤ C then counts C else 0) =
        counts B + ∑ C : KernelSpace k,
          if B < C then subtractKer weights m C else 0 := by
      rw [← hs, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro C _
      by_cases he : C = B
      · subst he
        simp
      · by_cases hl : B ≤ C
        · have hb : B < C := lt_of_le_of_ne hl (Ne.symm he)
          have hg := Submodule.finrank_lt_finrank_of_lt hb
          have hv : k < m + Module.finrank F C := by omega
          simp [he, hl, hb, ih C hv]
        · have hn : ¬B < C := fun z => hl z.le
          simp [he, hl, hn]
    rw [subtractKer, hupper B]
    exact Nat.sub_eq_of_eq_add key

section Familie

variable {α : Type*} [Fintype α] {V : α → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] [∀ i, Module.Finite F (V i)]

open scoped Classical in
/-- Die obere Summenidentität bleibt bei Summation über die Familie erhalten. -/
theorem aggregate_upper_sum (f : ∀ i, V i →ₗ[F] V i) (A : First k)
    (B : KernelSpace k) [Fintype (KernelSpace k)] :
    (∑ i : α, 2 ^ nullity (f i) A B) =
      ∑ C : KernelSpace k, if B ≤ C then ∑ i : α, exactKer (f i) A C else 0 := by
  calc
    (∑ i : α, 2 ^ nullity (f i) A B) =
        ∑ i : α, ∑ C : KernelSpace k, if B ≤ C then exactKer (f i) A C else 0 :=
      Finset.sum_congr rfl fun i _ => upper_sum (f i) A B
    _ = ∑ C : KernelSpace k, ∑ i : α, if B ≤ C then exactKer (f i) A C else 0 :=
      Finset.sum_comm
    _ = ∑ C : KernelSpace k, if B ≤ C then ∑ i : α, exactKer (f i) A C else 0 := by
      apply Finset.sum_congr rfl
      intro C _
      by_cases h : B ≤ C <;> simp [h]

/-- Die gebündelte Substitution zählt an jeder Stelle `B` die Summe der
Abbildungen mit Kern genau `B`. -/
theorem aggregate_exactKer (f : ∀ i, V i →ₗ[F] V i) (A : First k)
    (m : ℕ) (B : KernelSpace k) (hB : k < m + Module.finrank F B) :
    subtractKer (fun B => ∑ i : α, 2 ^ nullity (f i) A B) m B =
      ∑ i : α, exactKer (f i) A B :=
  subtractKer_eq (fun B => ∑ i : α, 2 ^ nullity (f i) A B)
    (fun C => ∑ i : α, exactKer (f i) A C)
    (fun B => aggregate_upper_sum f A B) m B hB

/-- Die Gesamtzahl der injektiven Verkettungsabbildungen einer endlichen
Familie entsteht durch eine einzige Rückwärtssubstitution. -/
theorem aggregate_monos (f : ∀ i, V i →ₗ[F] V i) (A : First k) :
    (∑ i : α, Nat.card (Monos (f i) A)) =
      subtractKer (fun B => ∑ i : α, 2 ^ nullity (f i) A B) (k+1) ⊥ := by
  have h := aggregate_exactKer f A (k+1) ⊥ (by omega)
  refine Eq.trans ?_ h.symm
  exact Finset.sum_congr rfl fun i _ => (exact_bot (f i) A).symm

/-- Die Summe der einzelnen Substitutionen stimmt mit der gebündelten überein. -/
theorem aggregate_descendKer (f : ∀ i, V i →ₗ[F] V i) (A : First k) :
    (∑ i : α, descendKer (nullity (f i) A) (k+1) ⊥) =
      subtractKer (fun B => ∑ i : α, 2 ^ nullity (f i) A B) (k+1) ⊥ := by
  rw [← aggregate_monos f A]
  exact Finset.sum_congr rfl fun i _ => (monos_rank (f i) A).symm

open scoped Classical in
/-- Obere Summenidentität mit Vielfachheiten `c i`, etwa Klassengrößen. -/
theorem weighted_upper_sum (c : α → ℕ) (f : ∀ i, V i →ₗ[F] V i) (A : First k)
    (B : KernelSpace k) [Fintype (KernelSpace k)] :
    (∑ i : α, c i * 2 ^ nullity (f i) A B) =
      ∑ C : KernelSpace k,
        if B ≤ C then ∑ i : α, c i * exactKer (f i) A C else 0 := by
  calc
    (∑ i : α, c i * 2 ^ nullity (f i) A B) =
        ∑ i : α, ∑ C : KernelSpace k,
          if B ≤ C then c i * exactKer (f i) A C else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [upper_sum (f i) A B, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro C _
      by_cases h : B ≤ C <;> simp [h]
    _ = ∑ C : KernelSpace k, ∑ i : α,
          if B ≤ C then c i * exactKer (f i) A C else 0 :=
      Finset.sum_comm
    _ = ∑ C : KernelSpace k,
          if B ≤ C then ∑ i : α, c i * exactKer (f i) A C else 0 := by
      apply Finset.sum_congr rfl
      intro C _
      by_cases h : B ≤ C <;> simp [h]

/-- Gewichtete Fassung: Vielfachheiten dürfen vor der einen gemeinsamen
Subtraktion in die Gewichte aufgenommen werden. -/
theorem weighted_monos (c : α → ℕ) (f : ∀ i, V i →ₗ[F] V i) (A : First k) :
    (∑ i : α, c i * Nat.card (Monos (f i) A)) =
      subtractKer (fun B => ∑ i : α, c i * 2 ^ nullity (f i) A B) (k+1) ⊥ := by
  have h := subtractKer_eq (fun B => ∑ i : α, c i * 2 ^ nullity (f i) A B)
    (fun C => ∑ i : α, c i * exactKer (f i) A C)
    (fun B => weighted_upper_sum c f A B) (k+1) ⊥ (by omega)
  refine Eq.trans ?_ h.symm
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fun n => c i * n) (exact_bot (f i) A).symm

end Familie

end Gruppen2048.Binary.Third.Interval
