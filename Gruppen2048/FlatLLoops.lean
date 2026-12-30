module
public import Gruppen2048.FlatLScripts
public import Gruppen2048.FlatLReach

@[expose] public section
namespace Gruppen2048.Flat.L
open Binary
set_option maxHeartbeats 2000000
set_option Elab.async false

set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

def SameImage (s : Node) (c : Row) : Prop :=
  idx s = idx (start c) ∧ ∀ u, has s u = has (start c) u
instance (s c) : Decidable (SameImage s c) := by unfold SameImage; infer_instance

theorem same_row : ∀ s c, SameImage s c → row s = c := by decide +kernel

theorem self_script : ∀ s, SameImage s (row s) →
    ∃ w ∈ ([] :: extras (kind (row s))), Matches (row s) s w := by decide +kernel

theorem script_node : ∀ c, ∀ w ∈ extras (kind c), ∃ s, row s = c ∧
    idx s = idx (start c) ∧ Matches c s w := by decide +kernel

theorem Fits.same_image {s : Node} {c : Row} {q r : Form}
    (h : Fits s q (root c r)) : SameImage s c := by
  refine ⟨h.1.symm,fun u => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [← h.full,has_std]
  rfl

set_option linter.concreteInstances false
variable [LayerFacts] [MoveFacts]

theorem root_eq {c k : Row} {a b : Bits}
    (f : (root k (form b)).M ≃* (root c (form a)).M) : c = k := by
  obtain ⟨s,rfl,h⟩ := from_root f
  exact same_row s k h.same_image

end Gruppen2048.Flat.L
