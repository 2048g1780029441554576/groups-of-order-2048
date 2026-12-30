module

public import Gruppen2048.CubicLineBits

/-! Summen über endliche Räume, deren Summand nur davon abhängt,
ob das Argument verschwindet. Anwendung auf die Kerne der Funktionale
aus einem Teilraum des Dualraums. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Interval

/-- Eine Summe, deren Summand außerhalb der Null konstant ist,
zerfällt in den Nullterm und ein Vielfaches des konstanten Wertes. -/
theorem sum_zero_split {α : Type} [Zero α] [Fintype α] (w : α → ℕ) (a b : ℕ)
    (hz : w 0 = a) (hn : ∀ x : α, x ≠ 0 → w x = b) :
    ∑ x : α, w x = a + (Nat.card α - 1) * b := by
  classical
  -- Anzahl der von Null verschiedenen Elemente
  have hc : (Finset.univ.erase (0 : α)).card = Nat.card α - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Nat.card_eq_fintype_card]
  -- Beitrag der von Null verschiedenen Elemente
  have hrest : ∑ x ∈ Finset.univ.erase (0 : α), w x = (Nat.card α - 1) * b := by
    calc
      ∑ x ∈ Finset.univ.erase (0 : α), w x
          = ∑ _x ∈ Finset.univ.erase (0 : α), b :=
            Finset.sum_congr rfl
              (fun x hx => hn x (Finset.ne_of_mem_erase hx))
      _ = (Nat.card α - 1) * b := by
            rw [Finset.sum_const, hc, smul_eq_mul]
  calc
    ∑ x : α, w x = w 0 + ∑ x ∈ Finset.univ.erase (0 : α), w x :=
      (Finset.add_sum_erase Finset.univ w (Finset.mem_univ (0 : α))).symm
    _ = a + (Nat.card α - 1) * b := by rw [hz, hrest]

variable {V : Type} [AddCommGroup V] [Module F V]

/-- Summe einer Gewichtsfunktion über die Kerndimensionen aller Funktionale
aus `Y`: Das Nullfunktional liefert den ganzen Raum, jedes andere Funktional
eine Hyperebene. -/
theorem sum_ker_planes (I : Submodule F V) (Y : Submodule F (Module.Dual F V))
    [Fintype Y]
    (hd : ∀ y : Module.Dual F V, y ≠ 0 →
      Module.finrank F (LinearMap.ker y) = Module.finrank F V - 1)
    (w : ℕ → ℕ) :
    (∑ y : Y, w (Module.finrank F (LinearMap.ker y.val) - Module.finrank F I)) =
    w (Module.finrank F V - Module.finrank F I) +
      (2^Module.finrank F Y - 1) *
        w (Module.finrank F V - 1 - Module.finrank F I) := by
  have : Module.Finite F Y := moduleFinite_of_finite Y
  have hY : Nat.card Y = 2 ^ Module.finrank F Y := card_eq_two_pow_finrank Y
  -- Der Kern des Nullfunktionals ist der ganze Raum.
  have hz : w (Module.finrank F (LinearMap.ker (0 : Y).val) - Module.finrank F I) =
      w (Module.finrank F V - Module.finrank F I) := by
    have h0 : LinearMap.ker (0 : Y).val = ⊤ := LinearMap.ker_eq_top.mpr rfl
    rw [h0, finrank_top]
  -- Jedes andere Funktional hat eine Hyperebene als Kern.
  have hn : ∀ y : Y, y ≠ 0 →
      w (Module.finrank F (LinearMap.ker y.val) - Module.finrank F I) =
      w (Module.finrank F V - 1 - Module.finrank F I) := by
    intro y hy
    have hv : y.val ≠ 0 := fun h => hy (Subtype.ext h)
    rw [hd y.val hv]
  have h := sum_zero_split
    (fun y : Y => w (Module.finrank F (LinearMap.ker y.val) - Module.finrank F I))
    (w (Module.finrank F V - Module.finrank F I))
    (w (Module.finrank F V - 1 - Module.finrank F I)) hz hn
  rw [hY] at h
  exact h

end Gruppen2048.Binary.Third.Interval
