module

public import Gruppen2048.CubicSectionCount

/-! Rückwärtssubstitution auf dem Verband der möglichen Kerne.
Die Ausgangswerte sind Dimensionen von Lösungsräumen linearer Systeme.
Kein Unterraum des großen Zielraums muss aufgelistet werden. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Interval

variable {V : Type} [AddCommGroup V] [Module F V] {k : ℕ}

abbrev KernelSpace (k : ℕ) := Submodule F (Vec k)

def vanish (f : V →ₗ[F] V) (A : First k) (B : KernelSpace k) :
    Submodule F (homs f A) where
  carrier := {X | B ≤ LinearMap.ker X.val}
  zero_mem' := fun x _ => show (0 : Vec k →ₗ[F] V) x = 0 from rfl
  add_mem' := by
    intro X Y hx hy x h
    change X.val x + Y.val x = 0
    rw [show X.val x = 0 from hx h,show Y.val x = 0 from hy h,add_zero]
  smul_mem' := by
    intro c X hx x h
    change c • X.val x = 0
    rw [show X.val x = 0 from hx h,smul_zero]

noncomputable def nullity (f : V →ₗ[F] V) (A : First k) (B : KernelSpace k) : ℕ :=
  Module.finrank F (vanish f A B)

noncomputable def exactKer (f : V →ₗ[F] V) (A : First k) (B : KernelSpace k) : ℕ :=
  Nat.card {X : homs f A // LinearMap.ker X.val = B}

theorem exact_bot (f : V →ₗ[F] V) (A : First k) :
    exactKer f A ⊥ = Nat.card (Monos f A) :=
  (Nat.card_congr (monosEquivKer f A)).symm

variable [Module.Finite F V]

theorem vanish_card (f : V →ₗ[F] V) (A : First k) (B : KernelSpace k) :
    Nat.card (vanish f A B) = 2 ^ nullity f A B := by
  have : Module.Finite F (homs f A) := moduleFinite_of_finite _
  exact card_eq_two_pow_finrank (vanish f A B)

open scoped Classical in
theorem upper_sum (f : V →ₗ[F] V) (A : First k) (B : KernelSpace k)
    [Fintype (KernelSpace k)] :
    2 ^ nullity f A B = ∑ C : KernelSpace k, if B ≤ C then exactKer f A C else 0 := by
  classical
  rw [← vanish_card]
  let g : vanish f A B → KernelSpace k := fun X => LinearMap.ker X.val.val
  rw [card_total_fibers g]
  apply Finset.sum_congr rfl
  intro C _
  by_cases h : B ≤ C
  · rw [ite_eq_left h]
    apply Nat.card_congr
    exact {
      toFun := fun X => ⟨X.val.val,X.property⟩
      invFun := fun X => ⟨⟨X.val,show B ≤ LinearMap.ker X.val.val from X.property.symm ▸ h⟩,
        X.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  · rw [ite_eq_right h]
    have : IsEmpty {X : vanish f A B // g X = C} := ⟨fun X =>
      h (X.property ▸ (show B ≤ g X.val from X.val.property))⟩
    exact Nat.card_of_isEmpty

open scoped Classical in
noncomputable def descendKer (n : KernelSpace k → ℕ) : ℕ → KernelSpace k → ℕ
  | 0, _ => 0
  | m+1, B =>
    let := Fintype.ofFinite (KernelSpace k)
    2 ^ n B - ∑ C : KernelSpace k, if B < C then descendKer n m C else 0

theorem descendKer_eq (f : V →ₗ[F] V) (A : First k) (m : ℕ) (B : KernelSpace k)
    (h : k < m + Module.finrank F B) :
    descendKer (nullity f A) m B = exactKer f A B := by
  classical
  let := Fintype.ofFinite (KernelSpace k)
  induction m generalizing B with
  | zero =>
    have hd := Submodule.finrank_le B
    rw [finrank_vec_frames] at hd
    omega
  | succ m ih =>
    rw [descendKer,upper_sum]
    suffices (∑ C : KernelSpace k, if B ≤ C then exactKer f A C else 0) =
        exactKer f A B + ∑ C : KernelSpace k,
          if B < C then descendKer (nullity f A) m C else 0 by
      exact Nat.sub_eq_of_eq_add this
    conv_rhs =>
      lhs
      rw [← Finset.sum_ite_eq' Finset.univ B (exactKer f A) |>.trans (ite_eq_left (Finset.mem_univ _))]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro C _
    by_cases he : B = C
    · subst C
      simp
    · by_cases hl : B ≤ C
      · have hb := lt_of_le_of_ne hl he
        have hg := Submodule.finrank_lt_finrank_of_lt hb
        have hv : k < m + Module.finrank F C := by omega
        simp [Ne.symm he,hl,hb,ih C hv]
      · simp [Ne.symm he,hl,show ¬B < C from fun z => hl z.le]

theorem monos_rank (f : V →ₗ[F] V) (A : First k) :
    Nat.card (Monos f A) = descendKer (nullity f A) (k+1) ⊥ := by
  rw [descendKer_eq _ _ _ _ (by omega),exact_bot]

end Gruppen2048.Binary.Third.Interval
