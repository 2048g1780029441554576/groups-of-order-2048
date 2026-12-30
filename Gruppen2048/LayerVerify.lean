module

public import Gruppen2048.LayerEncoded
public import Gruppen2048.LayerWeights

/-! Der Profilabschluss aus Rahmen, Gruppierungen und Gleichungscodes.
Die Überdeckung braucht nur tatsächlich auftretende Rahmen zu treffen. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third

variable {d e h k : ℕ}

theorem profile_realized (hs : d+e+h+k = 11) (hd : 0 < d) (he : 0 < e)
    (hh : 0 < h) (hk : 0 < k) {I : Type} [Fintype I] (a : I → Frame d e h k)
    (hsep : ∀ i j P, Link (a i) (a j) P → i = j)
    (hc : ∀ p : Fourth.Label d e h k, ∃ i P, Link (base p) (a i) P) :
    profileCount [d,e,h,k] = ∑ i, mass (a i) / Nat.card (stab (a i)) := by
  rw [profile_four hs hd he hh hk]
  have cover (t : Fourth.Label.Types d e h k) : ∃ i, project t = key (a i) := by
    obtain ⟨p,rfl⟩ := Quotient.exists_rep t
    obtain ⟨i,P,hP⟩ := hc p
    exact ⟨i,key_eq.mpr ⟨P,hP⟩⟩
  choose v hv using cover
  have heq (t) (i) : v t = i ↔ project t = key (a i) := by
    rw [hv,key_eq]
    exact ⟨fun h => h ▸ ⟨1,Link.refl _⟩,fun ⟨P,hP⟩ => hsep _ _ P hP⟩
  rw [card_total_fibers v]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← orbit_card,← fibre_card]
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) (fun t => heq t i))

structure Witness (a : Frame d e h k) (u : Eval.Block) where
  start : Start a.2
  groups : Grouping a u
  codes : ∀ i, start.Encoding (groups.rep i) (u.entries.get i).code

theorem witnessed {a : Frame d e h k} {u : Eval.Block}
    (hu : u.check = true) (w : Witness a u) :
    mass a / Nat.card (stab a) = u.term := by
  apply grouped _ _ w.groups hu
  intro i
  simp only [Eval.Block.check,Bool.and_eq_true,List.all_eq_true] at hu
  have he := hu.1.1.1 (u.entries.get i) (List.get_mem _ _)
  exact w.start.encoded_fixed _ (Bool.and_eq_true_iff.mp he).1 (w.codes i)

structure Certificate (d e h k : ℕ) (us : List Eval.Block) where
  frame : Fin us.length → Frame d e h k
  separated : ∀ i j P, Link (frame i) (frame j) P → i = j
  complete : ∀ p : Fourth.Label d e h k, ∃ i P, Link (base p) (frame i) P
  witnesses : ∀ i, Witness (frame i) (us.get i)

theorem verify (hs : d+e+h+k = 11) (hd : 0 < d) (he : 0 < e) (hh : 0 < h)
    (hk : 0 < k) {us : List Eval.Block} {N : ℕ} (w : Certificate d e h k us)
    (ht : Eval.checked us = true ∧ Eval.total us = N) :
    profileCount [d,e,h,k] = N := by
  rw [profile_realized hs hd he hh hk w.frame w.separated w.complete,← ht.2,
    Eval.total,list_sum_fin]
  exact Finset.sum_congr rfl fun i _ => witnessed (List.all_eq_true.mp ht.1 _ (List.get_mem us i))
    (w.witnesses i)

#print axioms profile_realized
#print axioms verify

end Gruppen2048.Binary.Fourth.Layer
