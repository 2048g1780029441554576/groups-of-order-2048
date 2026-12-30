module

public import Gruppen2048.LayerRootRowSwitchFullRank
public import Gruppen2048.LayerOrbLedger

/-! Extract a single genuine mark price from a verified rank-three frame. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold

namespace Space

open Third Third.Pairing Third.Wide Orb

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 1200000

theorem action_injective (a : Frame 3 4 3 1)
    (ht : ∀ i : Fin 8, (∀ j : Fin 3, a.2.C (unpack 3 i.val) (unit j) 0 = 0) →
      unpack 3 i.val = 0) : Function.Injective a.2.C := by
  intro x y he
  obtain ⟨i,hi⟩ := (unpack_bijective 3).surjective (x-y)
  apply sub_eq_zero.mp
  rw [← hi]
  apply ht
  intro j
  change unpack 3 i.val = x-y at hi
  rw [hi,map_sub,he,sub_self]
  rfl

theorem invoice {n v : ℕ} {a : Fin n → Frame 3 4 3 1} (L : Ledger a v) (i : Fin n)
    (hc : ∀ j, ∃ o : Start (a i).2, o.Explains ((L.groups i).rep j)
      ((L.block i).entries.get j).code) :
    Tall.fee (a i) = (L.block i).term ∧ Nat.card (stab (a i)) = (L.block i).order := by
  have hb : (L.block i).check = true :=
    List.all_eq_true.mp L.numbers.1 _ (List.get_mem L.blocks (i.cast L.len))
  constructor
  · apply grouped _ _ (L.groups i) hb
    intro j
    simp only [Eval.Block.check,Bool.and_eq_true,List.all_eq_true] at hb
    have hh := hb.1.1.1 _ ((L.block i).entries.get_mem j)
    obtain ⟨o,ho⟩ := hc j
    exact o.explained_fixed _ (Bool.and_eq_true_iff.mp hh).1 ho
  · let := Fintype.ofFinite (stab (a i))
    rw [card_total_fibers (L.groups i).part]
    simp only [Eval.Block.check,Bool.and_eq_true,beq_iff_eq] at hb
    rw [← hb.1.1.2,list_sum_fin]
    exact Finset.sum_congr rfl fun j _ => (L.groups i).weight j

#print axioms action_injective
#print axioms invoice

end Space

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold
