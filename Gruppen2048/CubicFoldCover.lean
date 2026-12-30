module

public import Gruppen2048.CubicFoldHigh

/-! Eine vollständige Liste für den Anteil ab Rang zwei. Die
Kardinalität kommt aus einer separaten Summe über kleine Matrizen.
Zum Ausschluss von Dubletten dient die Bitmaske des gesamten Trägers. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

open Gruppen2048.Binary.Third.Interval

variable {d e : ℕ} {P : First d} {gs us : List ℕ}

def supportCheck (d e : ℕ) (gs us : List ℕ) : Bool :=
  decide (0 < us.length) && decide (us.length ≤ e) &&
    boundedRank (d+1) us == us.length &&
    boundedRank (d+1) (us.map (actTarget d gs) ++ us) == us.length

abbrev allowedSupport (P : First d) (e : ℕ) (L : Submodule F (Target d)) : Prop :=
  L ≠ ⊥ ∧ Module.finrank F L ≤ e ∧ Stable (pullPair P) L

theorem supportCheck_ok (hg : DualColumns P gs) (h : supportCheck d e gs us = true) :
    allowedSupport P e (carrier d us) := by
  simp only [supportCheck,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have hr := (carrier_rank d us).symm.trans h.1.2
  refine ⟨?_,hr.le.trans h.1.1.2,(carrier_stable hg us).mpr (h.2.trans h.1.2.symm)⟩
  intro he
  exact h.1.1.1.ne ((Submodule.finrank_eq_zero.mpr he).symm.trans hr)

theorem high_sum_list {A : Type} (hg : DualColumns P gs)
    (he : e ≤ 6) (he' : min e (d+1) ≤ 5)
    (rows : List A) (v : A → List ℕ) (w : A → ℕ)
    (hc : rows.length = supportCount d e gs)
    (hn : (rows.map (fun a => spanMask d (v a))).Nodup)
    (hv : ∀ a ∈ rows, supportCheck d e gs (v a) = true)
    (hw : ∀ a ∈ rows, w a = highPart P e (carrier d (v a))) :
    Intrinsic.higherSum e P = (rows.map w).sum := by
  let inst := Fintype.ofFinite (Supports P e)
  let : Fintype (Subtype (allowedSupport P e)) := inst
  rw [higher_sum P he]
  exact (verified_sum (p := allowedSupport P e)
    rows (fun a => carrier d (v a)) w (highPart P e)
    (distinct_carriers d rows v hn) (hc.trans (supportCount_eq hg he'))
    (fun a ha => supportCheck_ok hg (hv a ha)) hw).symm

theorem high_sum_le {A : Type} (hg : DualColumns P gs)
    (he : e ≤ 6) (rows : List A) (v : A → List ℕ) (w : A → ℕ)
    (hn : (rows.map (fun a => spanMask d (v a))).Nodup)
    (hv : ∀ a ∈ rows, supportCheck d e gs (v a) = true)
    (hw : ∀ a ∈ rows, w a = highPart P e (carrier d (v a))) :
    (rows.map w).sum ≤ Intrinsic.higherSum e P := by
  let inst := Fintype.ofFinite (Supports P e)
  let : Fintype (Subtype (allowedSupport P e)) := inst
  rw [higher_sum P he]
  exact verified_subsum (p := allowedSupport P e)
    rows (fun a => carrier d (v a)) w (highPart P e)
    (distinct_carriers d rows v hn)
    (fun a ha => supportCheck_ok hg (hv a ha)) hw

end Gruppen2048.Binary.Third.Pairing.Fold
