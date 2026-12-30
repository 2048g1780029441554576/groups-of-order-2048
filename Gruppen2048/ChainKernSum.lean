module

public import Gruppen2048.ChainKernFold

/-! # Zusammensetzen der Zellen: aus Bahntafeln der Formen und Zellenzahlen wird die Gesamtzahl -/

@[expose] public section

namespace Gruppen2048.Chain.Two

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Flat Gruppen2048.PC
open Gruppen2048.Flat.Mask (Word Orbits edge flood flood_mem full_bit)
open Gruppen2048.Flat.S (X D Bits valQ form)

/-- Die Vertreter der Tafel treffen jede Bahn genau einmal. -/
theorem tally_bij {m : ℕ} {gs : List Word} {reps cs : List ℕ} {steps : ℕ} (h : tally m gs reps cs steps = true) :
    ∃ hr : ∀ i : Fin reps.length, reps[i] < 2^m, Function.Bijective fun i : Fin reps.length => (Quot.mk _ ⟨reps[i],hr i⟩ : Orbits m gs) := by
  have hc := tally_count h
  simp only [tally,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1,h2⟩,_⟩,_⟩ := h
  have hr (i : Fin reps.length) : reps[i] < 2^m := h1 _ (List.getElem_mem _)
  have fin : Finite (Orbits m gs) := Quot.finite _
  refine ⟨hr,Function.Surjective.bijective_of_nat_card_le (fun q => ?_) (by rw [Nat.card_fin,hc])⟩
  obtain ⟨x,rfl⟩ := Quot.exists_rep q
  have hx : (flood m gs steps (flags id reps)).testBit x.val = true := by rw [h2,full_bit,decide_eq_true x.isLt]
  obtain ⟨y,hy,he⟩ := flood_mem x hx
  obtain ⟨z,hz,hzy⟩ := (flag_iff _ _ _).mp hy
  obtain ⟨i,hi,hi'⟩ := List.mem_iff_getElem.mp hz
  exact ⟨⟨i,hi⟩,(congrArg (Quot.mk (edge m gs)) (Fin.ext (hi'.trans hzy))).trans he.symm⟩

/-- Die Nullform kommt nicht vor: sonst läge jedes Quadrat im Kern von W₂. -/
theorem Chart.ne_zero {Q : Type} [Group Q] {A : Q → F} {s : Std Q A} {y : Typ} {c : Bits} (k : Chart s y c) : c.val ≠ 0 := by
  intro h
  let K : Subgroup Q := {
    carrier := {q | q ∈ series Q 1 ∧ k.W 2 q = 0}
    one_mem' := ⟨one_mem _,Std.phi_zero (k.W_mul 2)⟩
    mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1,by rw [k.W_mul 2 _ ha.1 _ hb.1,ha.2,hb.2,add_zero]⟩
    inv_mem' := fun {a} ha => ⟨inv_mem ha.1,by
      have := k.W_mul 2 _ (inv_mem ha.1) _ ha.1
      rw [inv_mul_cancel,Std.phi_zero (k.W_mul 2),ha.2,add_zero] at this
      exact this.symm⟩ }
  have h0 (x : X) : valQ (form c) x = false := by
    rw [show c = ⟨0,by decide⟩ from Fin.ext h]
    have := S.act_toggle
    revert x; decide +kernel
  have h1 : series Q 1 ≤ K := closed_squares K fun q => ⟨p1 q,by
    have h2 := k.hc q
    rw [h0] at h2
    rcases scalar_cases (k.W 2 (q^2)) with h3 | h3
    · exact h3
    · rw [h3] at h2; exact absurd h2 (by decide)⟩
  obtain ⟨q,hq,_,hw⟩ := k.W_sur fun _ => 1
  have := (h1 hq).2
  rw [hw 2 (by decide)] at this
  exact one_ne_zero this

/-- Alle Zellen einer Liste (c,n) zu einem Typ. -/
def Cells (y : Typ) (R : List (ℕ × ℕ)) : Prop := ∀ e ∈ R, ∃ h : e.1 < 2^15, Cell y ⟨e.1,h⟩ e.2

theorem Cells.nil {y : Typ} : Cells y [] := fun _ h => absurd h List.not_mem_nil

theorem Cells.cons {y : Typ} {c n : ℕ} {R : List (ℕ × ℕ)} (h : c < 2^15) (h1 : Cell y ⟨c,h⟩ n) (h2 : Cells y R) : Cells y ((c,n)::R) :=
  List.forall_mem_cons.mpr ⟨⟨h,h1⟩,h2⟩

theorem Cells.append {y : Typ} {R R' : List (ℕ × ℕ)} (h1 : Cells y R) (h2 : Cells y R') : Cells y (R ++ R') :=
  fun e he => (List.mem_append.mp he).elim (h1 e) (h2 e)

theorem card_cells (R : Typ → List (ℕ × ℕ)) (hR : ∀ y, Cells y (R y))
    (ht : ∀ y : Typ, ∃ cs steps, tally 15 y.genes (0 :: (R y).map Prod.fst) cs steps = true) :
    Nat.card (Labels 5 3 1) = ∑ y : Typ, ((R y).map Prod.snd).sum := by
  choose cs steps ht using ht
  choose hr hb using fun y => tally_bij (ht y)
  have hc (i : Σ y, Fin (R y).length) := hR i.1 _ (List.getElem_mem i.2.isLt)
  choose lt p hp using hc
  have rep (i : Σ y, Fin (R y).length) : (0 :: (R i.1).map Prod.fst)[i.2.val+1]'(by simp) = ((R i.1)[i.2.val]).1 := by simp
  rw [card_pieces (I := Σ y, Fin (R y).length) (fun i => i.1) (fun i => ⟨_,lt i⟩) p ?_ ?_]
  · have fin (i) : Finite (Orbits (p i).m (p i).gs) := Quot.finite _
    rw [Nat.card_sigma,Finset.sum_congr rfl fun i _ => hp i,Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← List.sum_ofFn]
    refine congrArg List.sum (List.ext_getElem (by simp) fun i a b => by simp)
  · rintro ⟨y,i⟩ ⟨y',i'⟩ hy ho
    obtain rfl : y = y' := hy
    have h1 := (hb y).1 (a₁ := ⟨i.val+1,by simp⟩) (a₂ := ⟨i'.val+1,by simp⟩) (by
      refine Eq.trans ?_ (ho.trans ?_)
      · exact congrArg (Quot.mk _) (Fin.ext (rep ⟨y,i⟩))
      · exact congrArg (Quot.mk _) (Fin.ext (rep ⟨y,i'⟩).symm))
    have : i = i' := Fin.ext (by have := congrArg Fin.val h1; simpa using this)
    rw [this]
  · intro x
    obtain ⟨y,c,h⟩ := x.at_some
    obtain ⟨⟨j,hj⟩,he⟩ := (hb y).2 (Typ.orbit y c)
    have hx := x.at_orbit h he.symm
    cases j with
    | zero => obtain ⟨s,⟨k⟩⟩ := hx; exact absurd rfl k.ne_zero
    | succ j =>
      have hj' : j < (R y).length := by simpa using hj
      exact ⟨⟨y,⟨j,hj'⟩⟩,by
        convert hx using 1
        exact Fin.ext (rep ⟨y,⟨j,hj'⟩⟩).symm⟩

end Gruppen2048.Chain.Two
