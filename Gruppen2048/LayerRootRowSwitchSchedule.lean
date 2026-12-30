module

public import Gruppen2048.LayerRootRowSwitchOrigin

/-! The schedule visits each basis change and each translation exactly once. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold

namespace Space

open Third Third.Pairing Third.Wide Third.Support Orb Project
open scoped Classical

variable {w : ℕ} {c : Class} {ms : List Mark} {ts : List Ticket}

theorem tested (hw : w ≤ 2) :
    (schedule w).Nodup ∧ ∀ z ∈ schedule w, GoodMatrix w z.1 ∧ z.2 < 2^w := by
  interval_cases w <;> decide +kernel

noncomputable def pair (w : ℕ) (z : Mat × ℕ) : First w × Vec w :=
  (Orb.mat w z.1,unpack w z.2)

theorem oneToOne (hw : w ≤ 2) :
    Function.Injective (fun i => pair w ((schedule w).get i)) := by
  intro i j he
  have hi := (tested hw).2 _ ((schedule w).get_mem i)
  have hj := (tested hw).2 _ ((schedule w).get_mem j)
  have h := enc hi.1
  have hh : Orb.mat w ((schedule w).get i).1 = Orb.mat w ((schedule w).get j).1 :=
    congrArg Prod.fst he
  rw [hh] at h
  exact (tested hw).1.get_inj_iff.mp
    (Prod.ext (enc_inj h (enc hj.1)) (unpack_inj hi.2 hj.2 (congrArg Prod.snd he)))

noncomputable def grid (hw : w ≤ 2) : Fin (schedule w).length ≃ First w × Vec w :=
  let f := fun i => pair w ((schedule w).get i)
  Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨oneToOne hw,by
      rw [Nat.card_fin,schedule_card hw,Nat.card_prod,Nat.card_eq_fintype_card (α := Vec w),
        vec_card,Nat.mul_comm]⟩)

theorem sum_grid (hw : w ≤ 2) (f : First w → Vec w → ℕ) :
    ((schedule w).map (fun z => f (Orb.mat w z.1) (unpack w z.2))).sum =
      let := Fintype.ofFinite (First w)
      ∑ R : First w, ∑ z : Vec w, f R z := by
  let := Fintype.ofFinite (First w)
  rw [list_sum_fin,← Fintype.sum_prod_type']
  exact Equiv.sum_comp (grid hw) (fun u => f u.1 u.2)

theorem addresses (hc : c.valid w = true) :
    c.trials.map (fun t => (t.matrix,t.bits)) = schedule w :=
  eq_of_beq (Bool.and_eq_true_iff.mp hc).1

theorem slots (ht : Confirmed ms ts) (hc : Checked ms v)
    (i : Fin ms.length) (j : Fin (ms.get i).classes.length) :
    (chunk ts i j).length = (schedule (ms.get i).extra).length := by
  have he := addresses ((CheckedRow hc i).2 _ ((ms.get i).classes.get_mem j))
  have hh := congrArg List.length (ht.cuts i j)
  rw [← he]
  simpa only [classCuts,List.length_map] using hh

#print axioms tested
#print axioms oneToOne
#print axioms grid
#print axioms sum_grid
#print axioms slots

end Space

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold
