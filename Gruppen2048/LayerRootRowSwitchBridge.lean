module

public import Gruppen2048.LayerRootRowSwitchFamily
public import Gruppen2048.LayerRootRowSwitchSample

/-! A coordinate bijection for each trial suffices for the actual fixed-point sum. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold

namespace Space

open Third Third.Pairing Third.Wide Switch.Rooms Orb Project
open scoped Classical

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 1400000

variable {w : ℕ} {s : Family 3 4} (u : Switch.Mark s) (P : Switch.Mark.H u)
  (hw : w + Module.finrank F u.val.core = 3) (q : Witnesses u P hw)

noncomputable def solutions (R : First w) (z : Vec w) (f : Extensions u w) : Type :=
  if hf : Stable u P R f then (q R f hf).Part z else Empty

abbrev Domain (R : First w) (z : Vec w) := Σ f, solutions u P hw q R z f

theorem domain_card (R : First w) (z : Vec w) :
    Nat.card (Domain u P hw q R z) = familyCount u P hw q R z := by
  let := finiteFamily u w
  let := Fintype.ofFinite (Extensions u w)
  have h (f : Extensions u w) : Finite (solutions u P hw q R z f) := by
    unfold solutions
    split <;> infer_instance
  rw [Domain,Nat.card_sigma]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hf : Stable u P R f <;> simp [solutions,piece,hf]

structure Bridge (t : Ticket) (z : Mat × ℕ) where
  sample : Sample t
  coords : (Vec (4*w) × sample.domain) ≃
    Domain u P hw q (Orb.mat w z.1) (unpack w z.2)

theorem Bridge.card {t : Ticket} {z : Mat × ℕ} (a : Bridge u P hw q t z) :
    2^(4*w) * t.amount = familyCount u P hw q (Orb.mat w z.1) (unpack w z.2) := by
  have he := Nat.card_congr a.coords
  have hc : Nat.card (Vec (4*w)) = 2^(4*w) := by
    rw [Nat.card_eq_fintype_card,vec_card]
  rwa [Nat.card_prod,hc,a.sample.card,domain_card] at he

def Compares (ts : List Ticket) (zs : List (Mat × ℕ)) :=
  List.Forall₂ (fun t z => Nonempty (Bridge u P hw q t z)) ts zs

theorem prices {ts : List Ticket} {zs : List (Mat × ℕ)} (h : Compares u P hw q ts zs) :
    2^(4*w) * (ts.map Ticket.amount).sum =
      (zs.map fun z => familyCount u P hw q (Orb.mat w z.1) (unpack w z.2)).sum := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    obtain ⟨a⟩ := h
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.mul_add,
      Bridge.card u P hw q a,ih]

theorem priced {ts : List Ticket} {b : ℕ} (hs : w ≤ 2) (hb : 4*w + (b+w) = 27)
    (h : Compares u P hw q ts (schedule w)) :
    (ts.map Ticket.amount).sum = 2^(b+w) * raw u P hw := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (4*w))
  rw [prices u P hw q h,unroll u P hw q hs,← Nat.mul_assoc,← pow_add,hb]

#print axioms domain_card
#print axioms Bridge.card
#print axioms prices
#print axioms priced

end Space

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold
