module
public import Gruppen2048.FlatVTruth

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Tab

def value (m n : ℕ) := (m >>> (64*n)) % (2^64)

def Band (i : Index) (hi : Active i) (m l r : ℕ) :=
  ∀ n : Fin (grids i).size, l ≤ n.val → n.val < r → Right ⟨i,hi,n⟩ (value m n.val)

instance (i : Index) (hi : Active i) (m l r : ℕ) : Decidable (Band i hi m l r) := by
  unfold Band;infer_instance

theorem Band.join {i : Index} {hi : Active i} {m l b r : ℕ}
    (h : Band i hi m l b) (u : Band i hi m b r) : Band i hi m l r := by
  intro x hx hx'
  by_cases hh : x.val < b
  · exact h x hx hh
  exact u x (le_of_not_gt hh) hx'

theorem Band.finish {i : Index} {hi : Active i} {m : ℕ} (h : Band i hi m 0 (grids i).size)
    (n : Fin (grids i).size) : Site.Confirm ⟨i,hi,n⟩ (value m n.val) :=
  right (h n (Nat.zero_le _) n.isLt)

end Tab
end Gruppen2048.Flat.V
