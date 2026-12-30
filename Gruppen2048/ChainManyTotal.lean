module

public import Gruppen2048.ChainManyPack
public import Gruppen2048.ChainCount

/-! # Gesamtsumme und Prüfung der Siebliste -/

@[expose] public section

namespace Gruppen2048.Chain.Many

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Binary.Third.Pairing
open Gruppen2048.Binary.Third.Pairing.Fold Gruppen2048.Chain.Cell

variable {d k m : ℕ}

/-! ## Siebliste -/

/-- Der duale Wechsel auf Codes. -/
def starCode (k : ℕ) (as : List ℕ) (y : ℕ) : ℕ :=
  pack (fun j => (List.range k).foldr (fun i t => xor (y.testBit i && as[j]!.testBit i) t) false) (List.range k)

def closedMask (k : ℕ) (as : List ℕ) (M : ℕ) : Bool :=
  M.testBit 0 && (List.range (2^k)).all fun a => !M.testBit a || (M.testBit (starCode k as a) &&
    (List.range a).all fun b => !M.testBit b || M.testBit (a ^^^ b))

def sieveCheck (k : ℕ) (as : List ℕ) (ls : List (List ℕ × ℤ)) : Bool :=
  (ls.all fun p => p.1.all fun x => decide (x < 2^k)) &&
  (List.range (2^(2^k))).all fun M => !closedMask k as M ||
    (ls.map fun p => if p.1.all M.testBit then p.2 else 0).sum == if M == 1 then 1 else 0

theorem range_fin {M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) : ∑ i : Fin n, f i.val = ((List.range n).map f).sum := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp
  | succ n ih => simp [Finset.sum_range_succ,List.range_succ,ih]

theorem starCode_ok {A : First k} {as : List ℕ} (ha : Encodes A as) (y : ℕ) :
    unpack k (starCode k as y) = star A (unpack k y) := by
  have aux : ∀ (l : List ℕ) (f : ℕ → Bool), (if l.foldr (fun i t => xor (f i) t) false then (1:F) else 0) =
      (l.map fun i => if f i then (1:F) else 0).sum := by
    intro l f
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.foldr_cons,List.map_cons,List.sum_cons,← ih]
      generalize f i = a; generalize List.foldr (fun i t => xor (f i) t) false l = b
      revert a b; decide
  funext j
  have hj : j.val < (List.range k).length := by rw [List.length_range]; exact j.isLt
  change (if (pack _ (List.range k)).testBit j.val then (1:F) else 0) = _
  rw [pack_bit _ hj,getElem!_pos (List.range k) j.val hj,List.getElem_range,aux]
  change _ = ∑ i, unpack k y i * A (unit j) i
  rw [← range_fin (fun i => if (y.testBit i && as[j.val]!.testBit i) then (1:F) else 0) k]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ha.2.2 j]
  change _ = (if y.testBit i.val then (1:F) else 0) * (if as[j.val]!.testBit i.val then 1 else 0)
  generalize y.testBit i.val = a; generalize as[j.val]!.testBit i.val = b
  revert a b; decide

theorem sieve_masks {A : First k} {as : List ℕ} (ha : Encodes A as) {ls : List (List ℕ × ℤ)}
    (hls : (ls.all fun p => p.1.all fun x => decide (x < 2^k)) = true)
    (ht : ∀ (D : Submodule F (Vec k)) (M : ℕ), (M < 2^(2^k) ∧ ∀ v < 2^k, (M.testBit v = true ↔ unpack k v ∈ D)) →
      (!closedMask k as M || (ls.map fun p => if p.1.all M.testBit then p.2 else 0).sum == if M == 1 then 1 else 0) = true) :
    Sieve A ls := by
  classical
  intro D hD
  let g : ℕ → Bool := fun v => decide (unpack k v ∈ D)
  let M := pack g (List.range (2^k))
  have hM : ∀ v, v < 2^k → (M.testBit v = decide (unpack k v ∈ D)) := by
    intro v hv
    have hv' : v < (List.range (2^k)).length := by rw [List.length_range]; exact hv
    rw [pack_bit _ hv',getElem!_pos (List.range (2^k)) v hv',List.getElem_range]
  have hb : M < 2^(2^k) := by
    have := pack_bound g (List.range (2^k))
    rwa [List.length_range] at this
  have hstar : ∀ y, starCode k as y < 2^k := fun y => by
    have := pack_bound (fun j => (List.range k).foldr (fun i t => xor (y.testBit i && as[j]!.testBit i) t) false) (List.range k)
    rwa [List.length_range] at this
  have hc : closedMask k as M = true := by
    rw [closedMask,Bool.and_eq_true]
    refine ⟨?_,List.all_eq_true.mpr fun a ha' => ?_⟩
    · rw [hM 0 (Nat.two_pow_pos k),unpack_zero]; exact decide_eq_true D.zero_mem
    · have ha1 := List.mem_range.mp ha'
      by_cases h1 : unpack k a ∈ D
      · rw [Bool.or_eq_true]; right
        rw [Bool.and_eq_true]
        refine ⟨?_,List.all_eq_true.mpr fun b hb' => ?_⟩
        · rw [hM _ (hstar a),starCode_ok ha]; exact decide_eq_true (hD _ h1)
        · have hb1 := (List.mem_range.mp hb').trans ha1
          by_cases h2 : unpack k b ∈ D
          · rw [hM b hb1,hM _ (Nat.xor_lt_two_pow ha1 hb1),unpack_xor,decide_eq_true (D.add_mem h1 h2),Bool.or_true]
          · rw [hM b hb1,decide_eq_false h2]; rfl
      · rw [hM a ha1,decide_eq_false h1]; rfl
  have h1 := ht D M ⟨hb,fun v hv => by rw [hM v hv,decide_eq_true_iff]⟩
  rw [hc] at h1
  have h2 : (ls.map fun p => if p.1.all M.testBit then p.2 else 0).sum = if M == 1 then 1 else 0 := by
    have h3 := h1
    rw [Bool.not_true,Bool.false_or] at h3
    exact beq_iff_eq.mp h3
  have h4 : (ls.map fun p => if ∀ a, rows p.1 a ∈ D then p.2 else 0) = ls.map fun p => if p.1.all M.testBit then p.2 else 0 := by
    refine List.map_congr_left fun p hp => ?_
    have h5 := List.all_eq_true.mp (List.all_eq_true.mp hls p hp)
    have h6 : (∀ a, rows (k := k) p.1 a ∈ D) ↔ p.1.all M.testBit = true := by
      rw [List.all_eq_true]
      constructor
      · intro h x hx
        obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
        rw [hM _ (of_decide_eq_true (h5 _ hx))]
        exact decide_eq_true (h ⟨i,hi⟩)
      · intro h a
        have := h _ (List.getElem_mem a.isLt)
        rw [hM _ (of_decide_eq_true (h5 _ (List.getElem_mem a.isLt)))] at this
        exact of_decide_eq_true this
    by_cases h7 : ∀ a, rows (k := k) p.1 a ∈ D
    · rw [ite_eq_left h7,ite_eq_left (h6.mp h7)]
    · rw [ite_eq_right h7,ite_eq_right (fun e => h7 (h6.mpr e))]
  rw [h4,h2]
  have h8 : (M == 1) = true ↔ D = ⊥ := by
    rw [beq_iff_eq]
    constructor
    · intro e
      refine (Submodule.eq_bot_iff D).mpr fun w hw => ?_
      obtain ⟨i,rfl⟩ : ∃ i : Fin (2^k), unpack k i.val = w :=
        ((Fintype.bijective_iff_injective_and_card (fun i : Fin (2^k) => unpack k i.val)).mpr
          ⟨fun x y h => Fin.ext (unpack_bounded_inj x.isLt y.isLt h),by simp [Vec,F,ZMod.card]⟩).2 w
      have h9 := hM i.val i.isLt
      rw [decide_eq_true hw,e] at h9
      have h10 : i.val = 0 := by
        by_contra hne
        have : (1:ℕ).testBit i.val = false := by
          have h11 := Nat.testBit_two_pow_of_ne (n := 0) (m := i.val) (Ne.symm hne)
          exact h11
        rw [this] at h9; exact Bool.false_ne_true h9
      rw [h10,unpack_zero]
    · intro e
      refine Nat.eq_of_testBit_eq fun i => ?_
      by_cases hi : i < 2^k
      · rw [hM i hi,e]
        by_cases h0 : i = 0
        · rw [h0,unpack_zero]; exact decide_eq_true (Submodule.zero_mem _)
        · have h11 : (1:ℕ).testBit i = false := Nat.testBit_two_pow_of_ne (n := 0) (m := i) (Ne.symm h0)
          rw [h11]
          refine decide_eq_false fun h => h0 ?_
          exact unpack_bounded_inj hi (Nat.two_pow_pos k) (((Submodule.mem_bot F).mp h).trans (unpack_zero k).symm)
      · have h12 : 2^(2^k) ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
        have h13 : i ≠ 0 := fun e => hi (e ▸ Nat.two_pow_pos k)
        have h11 : (1:ℕ).testBit i = false := Nat.testBit_two_pow_of_ne (n := 0) (m := i) (Ne.symm h13)
        rw [h11,Nat.testBit_lt_two_pow (hb.trans_le h12)]
  by_cases h9 : D = ⊥
  · rw [ite_eq_left (h8.mpr h9),ite_eq_left h9]
  · rw [ite_eq_right (fun e => h9 (h8.mp e)),ite_eq_right h9]

theorem sieve_ok {A : First k} {as : List ℕ} (ha : Encodes A as) {ls : List (List ℕ × ℤ)} (h : sieveCheck k as ls = true) :
    Sieve A ls := by
  rw [sieveCheck,Bool.and_eq_true] at h
  exact sieve_masks ha h.1 fun D M hM => List.all_eq_true.mp h.2 M (List.mem_range.mpr hM.1)

end Gruppen2048.Chain.Many
