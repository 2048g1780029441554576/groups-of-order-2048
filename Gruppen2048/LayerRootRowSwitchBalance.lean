module

public import Gruppen2048.LayerRootRowSwitchTransport

/-! A single comparison per mark, including conjugacy and all ordered bases. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold

namespace Space

open Third Third.Pairing Third.Wide Project
open scoped Classical

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 1400000

variable {s : Family 3 4} {ms : List Mark} {ts : List Ticket} {v : ℕ}

abbrev Weighted (ts : List Ticket) (i : Fin ms.length) :=
  Σ j : Fin (ms.get i).classes.length,
    Fin ((ms.get i).classes.get j).weight × Inputs (chunk ts i j)

theorem weighted_card (ht : Confirmed ms ts) (hd : Shaped ts) (i : Fin ms.length) :
    Nat.card (Weighted ts i) = (ms.get i).points := by
  rw [Weighted,Nat.card_sigma,Mark.points,list_sum_fin]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.card_prod,Nat.card_fin,hd.countClass ht,← ht.classAmounts]
  rfl

abbrev Balance (u : Switch.Mark s) (ts : List Ticket) (i : Fin ms.length) :=
  (Vec (4*(ms.get i).extra) × Weighted ts i) ≃
    (First (ms.get i).extra × Switch.Direct.All u 3)

theorem factor_eq (m : Mark) (hs : m.extra ≤ 2)
    (hb : 4*m.extra + (m.shearBits+m.extra) = 27) :
    2^(4*m.extra) * factor m = Nat.card (First m.extra) * 2^27 := by
  rw [factor,schedule_card hs,← Nat.mul_assoc (2^m.shearBits),← pow_add,
    ← Nat.mul_assoc,← pow_add,hb,Nat.mul_comm]

theorem balance_iff (u : Switch.Mark s) (ht : Confirmed ms ts) (hd : Shaped ts)
    (hc : Checked ms v) (hf : factors ms = true) (i : Fin ms.length) :
    Nonempty (Balance u ts i) ↔ (ms.get i).points = factor (ms.get i) * u.points 3 := by
  let m := ms.get i
  have he : m.extra ≤ 2 := by
    have hh : 1 ≤ m.rank := (CheckedRow hc i).1
    unfold Mark.extra
    omega
  have hb : 4*m.extra + (m.shearBits+m.extra) = 27 :=
    eq_of_beq (List.all_eq_true.mp hf _ (ms.get_mem i))
  have card (X Y : Type) [Finite X] [Finite Y] :
      Nonempty (X ≃ Y) ↔ Nat.card X = Nat.card Y := by
    constructor
    · exact fun ⟨e⟩ => Nat.card_congr e
    · intro hy
      let := Fintype.ofFinite X
      let := Fintype.ofFinite Y
      rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at hy
      exact ⟨Fintype.equivOfCardEq hy⟩
  have hw : Nat.card (Vec (4*m.extra)) = 2^(4*m.extra) := by
    rw [Nat.card_eq_fintype_card,vec_card]
  rw [Balance,card,Nat.card_prod,Nat.card_prod,weighted_card ht hd,Switch.Direct.all_count,
    parameter_count,← Nat.mul_assoc,← factor_eq _ he hb,Nat.mul_assoc,hw]
  exact Nat.mul_right_inj (Nat.two_pow_pos _).ne'

theorem balance_price (u : Switch.Mark s) (ht : Confirmed ms ts) (hd : Shaped ts)
    (hc : Checked ms v) (hf : factors ms = true) (i : Fin ms.length)
    (ho : Nat.card (Switch.Mark.H u) = (ms.get i).order) :
    Nonempty (Balance u ts i) ↔ u.value 3 = (ms.get i).points / (ms.get i).divisor := by
  rw [balance_iff u ht hd hc hf i,Switch.Mark.exact_division,ho,← Nat.mul_assoc]
  obtain ⟨t,hh⟩ := hc.valid _ (ms.get_mem i)
  obtain ⟨hp,_,hm⟩ := Mark.correct hh
  have he : factor (ms.get i) * (ms.get i).order = (ms.get i).divisor := by
    rw [factor,Mark.divisor]
    ac_rfl
  rw [he,hm,Nat.mul_div_cancel_left _ hp,Nat.mul_right_inj hp.ne']
  exact eq_comm

#print axioms weighted_card
#print axioms factor_eq
#print axioms balance_iff
#print axioms balance_price

end Space

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold
