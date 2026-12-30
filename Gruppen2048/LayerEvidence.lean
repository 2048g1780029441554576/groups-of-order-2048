module

public import Gruppen2048.LayerBridge

/-! Die Nachweise für einzelne Gleichungscodes dürfen sich innerhalb
eines Blocks unterscheiden. Keine der drei Varianten nimmt den
Zahlwert der Fixpunktmenge als Hypothese. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third

variable {d e h k : ℕ}

namespace Start

variable {A : Datum d e h} {r : Next A k} (o : Start r) (P : Sym r)

inductive Explains (c : Eval.Code) : Prop
  | direct (order : Vec c.cols.length ≃ o.Stable P × Rest r)
      (equations : ∀ x, Eval.Holds c x ↔ o.Satisfies P (order x))
      (balance : c.m + Module.finrank F (Rest r) = Module.finrank F (Output P) + c.r)
  | reduced (w : o.Reduction P c)
  | projected (w : o.Encoding P c)

theorem explained_fixed {c : Eval.Code} (h : Eval.valid c = true) (w : o.Explains P c) :
    Nat.card (MulAction.fixedBy (Points r) P) = Eval.value c := by
  cases w with
  | direct e he hb => exact o.direct_fixed P h e he hb
  | reduced w => exact o.reduced_fixed P h w
  | projected w => exact o.encoded_fixed P h w

end Start

structure Evidence (d e h k : ℕ) (us : List Eval.Block) where
  frame : Fin us.length → Frame d e h k
  separated : ∀ i j P, Link (frame i) (frame j) P → i = j
  complete : ∀ p : Fourth.Label d e h k, ∃ i P, Link (base p) (frame i) P
  start : ∀ i, Start (frame i).2
  groups : ∀ i, Grouping (frame i) (us.get i)
  codes : ∀ i j, (start i).Explains ((groups i).rep j) ((us.get i).entries.get j).code

theorem verify_evidence (hs : d+e+h+k = 11) (hd : 0 < d) (he : 0 < e) (hh : 0 < h)
    (hk : 0 < k) {us : List Eval.Block} {N : ℕ} (w : Evidence d e h k us)
    (ht : Eval.checked us = true ∧ Eval.total us = N) :
    profileCount [d,e,h,k] = N := by
  rw [profile_realized hs hd he hh hk w.frame w.separated w.complete,← ht.2,
    Eval.total,list_sum_fin]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hu := List.all_eq_true.mp ht.1 _ (List.get_mem us i)
  apply grouped _ _ (w.groups i) hu
  intro j
  simp only [Eval.Block.check,Bool.and_eq_true,List.all_eq_true] at hu
  have hc := hu.1.1.1 _ (List.get_mem (us.get i).entries j)
  exact (w.start i).explained_fixed _ (Bool.and_eq_true_iff.mp hc).1 (w.codes i j)

#print axioms verify_evidence

end Gruppen2048.Binary.Fourth.Layer
