module

public import Gruppen2048.LayerRootRowSwitchChoose

/-! Sum the actual shear equations over the stable independent families. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold

namespace Space

open Third Third.Pairing Third.Wide Switch.Rooms Orb
open scoped Classical

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 1500000

variable {w : ℕ} {s : Family 3 4} (u : Switch.Mark s) (P : Switch.Mark.H u)
  (hw : w + Module.finrank F u.val.core = 3)

abbrev Extensions (w : ℕ) := Switch.Rows.Family (Vec w) (W u)

def Stable (R : First w) (f : Extensions u w) :=
  Switch.Rows.change f R = Switch.Rows.act (quotient u (u.action P) (u.invariant P)) f

noncomputable def target (f : Extensions u w) :=
  u.frame ((lower u hw).symm (Switch.Rows.spanOf f))

theorem fixes {R : First w} {f : Extensions u w} (ht : Stable u P R f) :
    P.val ∈ stab (target u hw f) := by
  rw [target,u.stable_iff P,← stable u _ hw (u.invariant P),Equiv.apply_symm_apply]
  have he := Switch.Rows.span_change f R
  rw [show Switch.Rows.change f R = _ from ht] at he
  have hh := congrArg Subtype.val he
  change LinearMap.range (_ ∘ₗ f.val) = LinearMap.range f.val at hh
  rw [LinearMap.range_comp] at hh
  exact hh

abbrev Witnesses := ∀ R : First w, ∀ f : Extensions u w, Stable u P R f → Word (target u hw f) P.val w

theorem words_of_starts (bits : Params 3 4 3 1 → Vec w)
    (ho : ∀ f : Extensions u w, Nonempty (Start (target u hw f).2)) :
    Nonempty (Witnesses u P hw) := by
  refine ⟨fun R f hf => ?_⟩
  exact (Word.exists_of_start (Classical.choice (ho f)) (fixes u P hw hf) bits).choose

variable (q : Witnesses u P hw)

noncomputable def piece (R : First w) (z : Vec w) (f : Extensions u w) :=
  if hf : Stable u P R f then Nat.card ((q R f hf).Part z) else 0

noncomputable def familyCount (R : First w) (z : Vec w) :=
  let := finiteFamily u w
  let := Fintype.ofFinite (Extensions u w)
  ∑ f, piece u P hw q R z f

theorem total_pieces (R : First w) (f : Extensions u w) :
    (∑ z, piece u P hw q R z f) =
      2^27 * (if Stable u P R f then Tall.counts (target u hw f) P.val else 0) := by
  by_cases hf : Stable u P R f
  · simp only [piece,dite_eq_left hf,ite_eq_left hf]
    exact (q R f hf).pieces
  · simp [piece,hf]

theorem unroll (hs : w ≤ 2) :
    ((schedule w).map (fun z => familyCount u P hw q (Orb.mat w z.1) (unpack w z.2))).sum =
      2^27 * raw u P hw := by
  let := Fintype.ofFinite (First w)
  let := finiteFamily u w
  let := Fintype.ofFinite (Extensions u w)
  rw [sum_grid hs (familyCount u P hw q)]
  unfold raw
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun R _ => ?_
  unfold familyCount
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [total_pieces,target]
  by_cases hf : Stable u P R f <;> unfold Stable at * <;> simp only [hf,ite_true,ite_false]

#print axioms fixes
#print axioms words_of_starts
#print axioms total_pieces
#print axioms unroll

end Space

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold
