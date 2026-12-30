module

public import Gruppen2048.ChainDuoData
public import Gruppen2048.ChainKernSum

/-! # Zusammensetzen der Zellen (d = 4, e = 4) -/

@[expose] public section

namespace Gruppen2048.Chain.Two.Duo

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Flat Gruppen2048.PC
open Gruppen2048.Flat.Mask (Word Orbits edge flood flood_mem full_bit)
open Gruppen2048.Flat.L (X D valQ form bool)

/-- V₁, V₂, CA, CB sind bei jeder Karte unabhängig. -/
theorem Chart.free {Q : Type} [Group Q] {a : Base Q} {s : Std Q a.c} {y : Typ} {c : Bits} (k : Chart s y c) {r : ℕ} (h0 : r ≠ 0) (hr : r < 16) :
    tabR y c r ≠ 0 := by
  intro h
  have surj : ∀ r < 16, ∃ l0 l1 l2 l3 : F, code4 l0 l1 l2 l3 = r := by decide +kernel
  obtain ⟨l0,l1,l2,l3,rfl⟩ := surj r hr
  let g (q : Q) : F := l0 * k.W 0 q + l1 * k.W 1 q + l2 * k.W 2 q + l3 * k.W 3 q
  have gm : ∀ p ∈ series Q 1, ∀ q ∈ series Q 1, g (p*q) = g p + g q := fun p hp q hq => by
    change l0 * k.W 0 (p*q) + l1 * k.W 1 (p*q) + l2 * k.W 2 (p*q) + l3 * k.W 3 (p*q) = _
    rw [k.W_mul 0 p hp q hq,k.W_mul 1 p hp q hq,k.W_mul 2 p hp q hq,k.W_mul 3 p hp q hq]
    change _ = (_ + _ + _ + _) + (_ + _ + _ + _); ring
  let K : Subgroup Q := {
    carrier := {q | q ∈ series Q 1 ∧ g q = 0}
    one_mem' := ⟨one_mem _,Std.phi_zero gm⟩
    mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1,by rw [gm _ ha.1 _ hb.1,ha.2,hb.2,add_zero]⟩
    inv_mem' := fun {a} ha => ⟨inv_mem ha.1,by
      have := gm _ (inv_mem ha.1) _ ha.1
      rw [inv_mul_cancel,Std.phi_zero gm,ha.2,add_zero] at this
      exact this.symm⟩ }
  have h1 : series Q 1 ≤ K := closed_squares K fun q => ⟨p1 q,by
    have h2 := tabR_bit y c (code4 l0 l1 l2 l3) (cn k q) hr (cn_lt k q)
    rw [h,Nat.zero_testBit,vec_cn,k.comb_eval] at h2
    exact Flat.L.bool_inj (h2.symm.trans (by simp [Flat.L.bool]))⟩
  have z (m : ℕ) (hm : m < 4) : (if m = 0 then l0 else if m = 1 then l1 else if m = 2 then l2 else l3) = 0 := by
    obtain ⟨q,hq,_,hw⟩ := k.W_sur fun j => if j = m then 1 else 0
    have h3 : l0 * k.W 0 q + l1 * k.W 1 q + l2 * k.W 2 q + l3 * k.W 3 q = 0 := (h1 hq).2
    rw [hw 0 (by decide),hw 1 (by decide),hw 2 (by decide),hw 3 (by decide)] at h3
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simpa using h3
  have z0 : l0 = 0 := z 0 (by decide)
  have z1 : l1 = 0 := z 1 (by decide)
  have z2 : l2 = 0 := z 2 (by decide)
  have z3 : l3 = 0 := z 3 (by decide)
  rw [z0,z1,z2,z3] at h0
  exact h0 (by decide)

/-- Ausgeschlossene Vertreter (c,r): die Kombination r der vier Formen verschwindet. -/
def Out (y : Typ) (E : List (ℕ × ℕ)) : Bool := E.all fun e => decide (e.1 < 2^20) && decide (0 < e.2) && decide (e.2 < 16) && tabR y e.1 e.2 == 0

/-- Alle Zellen einer Liste (c,n) zu einem Typ. -/
def Rooms (y : Typ) (R : List (ℕ × ℕ)) : Prop := ∀ e ∈ R, ∃ h : e.1 < 2^20, Room y ⟨e.1,h⟩ e.2

theorem Rooms.nil {y : Typ} : Rooms y [] := fun _ h => absurd h List.not_mem_nil

theorem Rooms.cons {y : Typ} {c n : ℕ} {R : List (ℕ × ℕ)} (h : c < 2^20) (h1 : Room y ⟨c,h⟩ n) (h2 : Rooms y R) : Rooms y ((c,n)::R) :=
  List.forall_mem_cons.mpr ⟨⟨h,h1⟩,h2⟩

theorem Rooms.append {y : Typ} {R R' : List (ℕ × ℕ)} (h1 : Rooms y R) (h2 : Rooms y R') : Rooms y (R ++ R') :=
  fun e he => (List.mem_append.mp he).elim (h1 e) (h2 e)

theorem card_rooms (E R : Typ → List (ℕ × ℕ)) (hE : ∀ y, Out y (E y) = true) (hR : ∀ y, Rooms y (R y))
    (ht : ∀ y : Typ, ∃ cs steps, tally 20 (genes y) ((E y).map Prod.fst ++ (R y).map Prod.fst) cs steps = true) :
    Nat.card (Labels 4 4 1) = ∑ y : Typ, ((R y).map Prod.snd).sum := by
  choose cs steps ht using ht
  choose hr hb using fun y => tally_bij (ht y)
  have hc (i : Σ y, Fin (R y).length) := hR i.1 _ (List.getElem_mem i.2.isLt)
  choose lt p hp using hc
  have len (y) : ((E y).map Prod.fst ++ (R y).map Prod.fst).length = (E y).length + (R y).length := by simp
  have rep (i : Σ y, Fin (R y).length) (h) : ((E i.1).map Prod.fst ++ (R i.1).map Prod.fst)[(E i.1).length+i.2.val]'h = ((R i.1)[i.2.val]).1 := by
    rw [List.getElem_append_right (by simp)]; simp
  rw [card_pieces (I := Σ y, Fin (R y).length) (fun i => i.1) (fun i => ⟨_,lt i⟩) p ?_ ?_]
  · have fin (i) : Finite (Orbits (p i).m (p i).gs) := Quot.finite _
    rw [Nat.card_sigma,Finset.sum_congr rfl fun i _ => hp i,Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← List.sum_ofFn]
    refine congrArg List.sum (List.ext_getElem (by simp) fun i a b => by simp)
  · rintro ⟨y,i⟩ ⟨y',i'⟩ hy ho
    obtain rfl : y = y' := hy
    have h1 := (hb y).1 (a₁ := ⟨(E y).length+i.val,by rw [len]; omega⟩) (a₂ := ⟨(E y).length+i'.val,by rw [len]; omega⟩) (by
      refine Eq.trans ?_ (ho.trans ?_)
      · exact congrArg (Quot.mk _) (Fin.ext (rep ⟨y,i⟩ _))
      · exact congrArg (Quot.mk _) (Fin.ext (rep ⟨y,i'⟩ _).symm))
    have : i = i' := Fin.ext (by have := congrArg Fin.val h1; simpa using this)
    rw [this]
  · intro x
    obtain ⟨y,c,h⟩ := at_some x
    obtain ⟨⟨j,hj⟩,he⟩ := (hb y).2 (orbit y c)
    have hx := at_orbit h he.symm
    by_cases hl : j < (E y).length
    · obtain ⟨s,⟨k⟩⟩ := hx
      have h2 := List.all_eq_true.mp (hE y) _ (List.getElem_mem hl)
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h2
      refine absurd ?_ (k.free (Nat.pos_iff_ne_zero.mp h2.1.1.2) h2.1.2)
      have e : ((E y).map Prod.fst ++ (R y).map Prod.fst)[j]'hj = ((E y)[j]).1 := by
        rw [List.getElem_append_left (by simpa using hl)]; simp
      exact (congrArg (fun c => tabR y c _) e).trans h2.2
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hl)
      have hj' : t < (R y).length := by rw [len] at hj; omega
      exact ⟨⟨y,⟨t,hj'⟩⟩,by
        convert hx using 1
        exact Fin.ext (rep ⟨y,⟨t,hj'⟩⟩ _).symm⟩

end Gruppen2048.Chain.Two.Duo
