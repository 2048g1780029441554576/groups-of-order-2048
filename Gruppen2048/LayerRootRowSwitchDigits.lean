module

public import Gruppen2048.LayerRootRowSwitchRated

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space

open Third Third.Pairing Third.Wide Third.Support Orb Switch

set_option Elab.async false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace Index

def dropSlot (cs : List Credit) : List Credit :=
  cs.filterMap (fun x => if x.1 = 0 then none else some (x.1 - 1,x.2))

def weight (cs : List Credit) := (cs.map Prod.snd).sum

def packed (p : ℕ) (cs : List Credit) :=
  (cs.map (fun x => x.2 * p^x.1)).sum

def sequence (p : ℕ) (vs : List ℕ) := vs.foldr (fun v r => v+p*r) 0

variable (p : ℕ) (cs : List Credit)

theorem split_digit :
    packed p cs = tally cs 0 + p * packed p (dropSlot cs) := by
  induction cs with
  | nil => simp [packed,tally,dropSlot]
  | cons c cs ih =>
    obtain ⟨i,v⟩ := c
    cases i with
    | zero =>
      simp only [packed,tally,dropSlot] at *
      simp [ih,Nat.add_assoc]
    | succ i =>
      simp only [packed,tally,dropSlot] at *
      simp [ih,pow_succ,mul_add]
      ring

theorem limits : tally cs 0 ≤ weight cs ∧ weight (dropSlot cs) ≤ weight cs := by
  induction cs with
  | nil => simp [tally,weight,dropSlot]
  | cons c cs ih =>
    obtain ⟨i,v⟩ := c
    cases i <;> simp [tally,weight,dropSlot] at * <;> omega

theorem tally_next (i : ℕ) : tally cs (i+1) = tally (dropSlot cs) i := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨j,v⟩ := c
    cases j <;> simp [tally,dropSlot] at * <;> exact ih

theorem digits {p : ℕ} {vs : List ℕ} {cs : List Credit}
    (hc : weight cs < p) (hv : vs.sum < p)
    (he : packed p cs = sequence p vs) : ∀ i : Fin vs.length, tally cs i.val = vs.get i := by
  induction vs generalizing cs with
  | nil => intro i; exact Fin.elim0 i
  | cons v vs ih =>
    rw [List.sum_cons] at hv
    have hl := (limits cs).1.trans_lt hc
    have hr := (limits cs).2.trans_lt hc
    rw [split_digit] at he
    change tally cs 0 + p * packed p (dropSlot cs) = v + p * sequence p vs at he
    have ht := congrArg (· % p) he
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl,
      Nat.mod_eq_of_lt (show v < p by omega)] at ht
    rw [ht] at he
    have hk := Nat.eq_of_mul_eq_mul_left (show 0 < p by omega) (Nat.add_left_cancel he)
    intro i
    refine Fin.cases ht (fun j => ?_) i
    exact (tally_next cs j.val).trans (ih hr (by omega) hk j)

#print axioms split_digit
#print axioms limits
#print axioms tally_next
#print axioms digits

end Index

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space
