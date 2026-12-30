module

public import Gruppen2048.LayerRootRowSwitchDomains
public import Gruppen2048.LayerRootRowSwitchFamily
public import Gruppen2048.LayerSwitchDirect

/-! Compare active coordinates with the actual words, allowing empty fibres. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold

namespace Space

open Third Third.Pairing Third.Wide Switch.Rooms Orb Project
open scoped Classical

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 1500000

variable {w : ℕ} {s : Family 3 4} (u : Switch.Mark s) (P : Switch.Mark.H u)
  (hw : w + Module.finrank F u.val.core = 3)

noncomputable def Actual (R : First w) (f : Extensions u w) : Type :=
  if Stable u P R f then Switch.Direct.solutions (target u hw f) P.val else Empty

abbrev Joint := Σ R, Σ f, Actual u P hw R f

theorem actual_card (R : First w) (f : Extensions u w) :
    Nat.card (Actual u P hw R f) =
      2^27 * (if Stable u P R f then Tall.counts (target u hw f) P.val else 0) := by
  by_cases hf : Stable u P R f
  · rw [Actual,ite_eq_left hf,Switch.Direct.solution_count,parameter_count,ite_eq_left hf]
  · simp [Actual,hf]

theorem joint_card : Nat.card (Joint u P hw) = 2^27 * raw u P hw := by
  let := Fintype.ofFinite (First w)
  let := finiteFamily u w
  let := Fintype.ofFinite (Extensions u w)
  have he (R : First w) (f : Extensions u w) : Finite (Actual u P hw R f) := by
    unfold Actual
    split <;> infer_instance
  rw [Joint,Nat.card_sigma]
  unfold raw
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [Nat.card_sigma,Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [actual_card,target]
  by_cases hf : Stable u P R f <;> unfold Stable at * <;> simp only [hf,ite_true,ite_false]

theorem rooms_card : Nat.card (Joint u P hw) =
    Nat.card (First w × Switch.Direct.FamilySet u 3 P.val) := by
  rw [joint_card,raw_eq,Nat.card_prod,Switch.Direct.family_count,parameter_count,Nat.mul_left_comm]

theorem match_inputs {b : ℕ} {ts : List Ticket} (hb : 4*w + (b+w) = 27)
    (ht : Nat.card (Inputs ts) = (ts.map Ticket.amount).sum)
    (he : (Vec (4*w) × Inputs ts) ≃ Joint u P hw) :
    (ts.map Ticket.amount).sum = 2^(b+w) * raw u P hw := by
  have hh := Nat.card_congr he
  have hc : Nat.card (Vec (4*w)) = 2^(4*w) := by
    rw [Nat.card_eq_fintype_card,vec_card]
  rw [Nat.card_prod,hc,ht,joint_card] at hh
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (4*w))
  rw [hh,← Nat.mul_assoc,← pow_add,hb]

#print axioms actual_card
#print axioms joint_card
#print axioms rooms_card
#print axioms match_inputs

end Space

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold
