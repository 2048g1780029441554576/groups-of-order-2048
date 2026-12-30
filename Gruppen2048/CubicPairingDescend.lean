module

public import Gruppen2048.CubicPairingEmbed

/-! Die Funktionale mit I im Kern werden auf V/I als eigener
Unterraum erfasst. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

open Gruppen2048.Binary.Third.Interval

variable {V : Type} [AddCommGroup V] [Module F V] {k : ℕ}

def pullQuot (I : Submodule F V) : Module.Dual F (V ⧸ I) →ₗ[F] Module.Dual F V where
  toFun y := y.comp I.mkQ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def descended (I : Submodule F V) (Y : Submodule F (Module.Dual F V)) :=
  Y.comap (pullQuot I)

def descendEquiv (I : Submodule F V) (Y : Submodule F (Module.Dual F V))
    (h : ∀ y : Y, I ≤ LinearMap.ker y.val) : Y ≃ descended I Y where
  toFun y := ⟨I.liftQ y.val (h y),show pullQuot I (I.liftQ y.val (h y)) ∈ Y from y.property⟩
  invFun z := ⟨pullQuot I z.val,z.property⟩
  left_inv _ := rfl
  right_inv z := by
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    obtain ⟨x,rfl⟩ := I.mkQ_surjective w
    rfl

theorem descend_sum (f : V →ₗ[F] V) (I : Submodule F V) (hi : Stable f I)
    (Y : Submodule F (Module.Dual F V)) (h : ∀ y : Y, I ≤ LinearMap.ker y.val)
    (hk : ∀ y : Y, Stable f (LinearMap.ker y.val)) (A : First k) (B : KernelSpace k)
    [Fintype Y] [Fintype (descended I Y)] :
    (∑ y : Y, Nat.card (vanish (sectionMap f I (LinearMap.ker y.val) hi (hk y)) A B)) =
      ∑ z : descended I Y, Nat.card (LinearMap.ker (test (common (induced f I hi) A B) z.val)) := by
  rw [← Equiv.sum_comp (descendEquiv I Y h)]
  exact Finset.sum_congr rfl fun y _ => kernel_card f I hi y.val (h y) (hk y) A B

end Gruppen2048.Binary.Third.Pairing
