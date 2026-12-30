module

public import Gruppen2048.CubicFoldStrict
public import Gruppen2048.CubicFoldMask

/-! Eine kleine Matrix in den Koordinaten eines Trägers genügt, um
die erwartete Zahl seiner echten stabilen Unterräume zu bestimmen. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

open Gruppen2048.Binary.Third.Interval

variable {d : ℕ} {P : First d} {gs us cs : List ℕ}

def insideCheck (d : ℕ) (gs us cs : List ℕ) : Bool :=
  cs.length == us.length && cs.all (fun c => decide (c < 2^us.length)) &&
    (List.range us.length).all (fun j =>
      applyBits us cs[j]! == actTarget d gs us[j]!)

theorem insideCheck_ok (hg : DualColumns P gs)
    (hr : boundedRank (d+1) us = us.length)
    (hs : Stable (pullPair P) (carrier d us)) (hc : insideCheck d gs us cs = true) :
    Represents (V := ↥(carrier d us)) (carrierFrame d us hr).symm (inside (pullPair P) (carrier d us) hs) cs := by
  simp only [insideCheck,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
    decide_eq_true_eq,List.mem_range] at hc
  refine ⟨hc.1.1,hc.1.2,?_⟩
  intro j
  change (carrierFrame d us hr).symm (inside (pullPair P) (carrier d us) hs
    (carrierFrame d us hr (unit j))) = _
  apply (carrierFrame d us hr).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [inside_val,carrierFrame_val d us hr (unpack _ _)]
  apply targetMap_injective d
  rw [← basisAt_apply,hc.2 j.val j.isLt]
  exact (actTarget_ok hg (carrierFrame_word d us hr j (unit j) (fun _ => rfl))).symm

def properCount (n : ℕ) (cs : List ℕ) :=
  if n = 0 then 0 else stableCount n (n-1) cs

theorem properCount_eq (hg : DualColumns P gs)
    (hr : boundedRank (d+1) us = us.length) (h6 : us.length ≤ 6)
    (hs : Stable (pullPair P) (carrier d us)) (hc : insideCheck d gs us cs = true) :
    properCount us.length cs = Nat.card (StrictUnder P (carrier d us)) := by
  have : Module.Finite F (Target d) := carrier_target_finite d
  have hdim := (carrier_rank d us).symm.trans hr
  rw [properCount]
  split
  next hz =>
    rw [Submodule.finrank_eq_zero.mp (hdim.trans hz),strict_bot]
  next hz =>
    have hn : carrier d us ≠ ⊥ := fun h =>
      hz (hdim.symm.trans (Submodule.finrank_eq_zero.mpr h))
    have hi := inside_inj (pullPair P) (pull_injective P) (carrier d us) hs
    rw [strict_card P _ hs hn,hdim]
    exact stableCount_eq (V := ↥(carrier d us)) (carrierFrame d us hr).symm _ hi (insideCheck_ok hg hr hs hc)
      (by omega)

end Gruppen2048.Binary.Third.Pairing.Fold
