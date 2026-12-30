module

public import Gruppen2048.BitRank
public import Gruppen2048.CubicWordRank

/-! Ränge gepackter Wortlisten. Alle Zeilen stehen in einer einzigen Zahl,
ein Pivotschritt bereinigt sämtliche übrigen Zeilen durch eine
Multiplikation und ein XOR. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Support

open Pairing BitRank

/-- Die ersten `n` Ziffern zur Basis `2^s`. -/
def digits (s : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, M => M % 2^s :: digits s n (M >>> s)

/-- Die Zahl mit `n` Ziffern eins. -/
def ones (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^s * ones s n + 1

/-- Das niedrigste gesetzte Bit einer Zahl unter `q = 2^s`. -/
def low (q x : ℕ) : ℕ := Nat.land x (Nat.sub q x)

def wipe (o q x R : ℕ) : ℕ :=
  Nat.xor R (Nat.mul (Nat.land (Nat.div R (low q x)) o) x)

/-- Elimination auf der gepackten Matrix. Der Logarithmus wird vermieden,
weil er im Kernel teuer ist. -/
def packGo (o s q : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ => 0) (fun _ ih => fun M =>
    (fun x R => Bool.casesOn (Nat.beq x 0) (Nat.succ (ih (wipe o q x R))) (ih R))
      (Nat.mod M q) (Nat.shiftRight M s))

theorem digits_length (s n M : ℕ) : (digits s n M).length = n := by
  induction n generalizing M with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih _)

theorem digits_bound (s n M : ℕ) : ∀ x ∈ digits s n M, x < 2^s := by
  induction n generalizing M with
  | zero => intro x hx; simp [digits] at hx
  | succ n ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · exact ih _ x hx

theorem low_eq {s x : ℕ} (hx : x ≠ 0) (hl : x < 2^s) :
    ∃ p, p < s ∧ low (2^s) x = 2^p ∧ x.testBit p = true := by
  obtain ⟨p,y,⟨k,rfl⟩,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hx
  have hp : p < s := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) hl
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_lt hp
  have hk : k < 2^t := by
    have h2 : 2^p * (2*k+1) < 2^p * 2^(t+1) := by rw [← Nat.pow_add]; exact hl
    have h3 := Nat.lt_of_mul_lt_mul_left h2
    rw [Nat.pow_succ] at h3
    omega
  refine ⟨p,hp,?_,?_⟩
  · have hs : 2^(p+t+1) - 2^p*(2*k+1) = 2^p*(2*(2^t-(k+1))+1) := by
      rw [Nat.add_assoc,Nat.pow_add,← Nat.mul_sub,Nat.pow_succ]
      congr 1
      omega
    change (2^p*(2*k+1)) &&& (2^(p+t+1) - 2^p*(2*k+1)) = _
    rw [hs]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_land,Nat.testBit_two_pow_mul,Nat.testBit_two_pow_mul,Nat.testBit_two_pow]
    by_cases hi : p ≤ i
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [Nat.add_sub_cancel_left]
      cases j with
      | zero => simp [Nat.testBit_zero]
      | succ j =>
        rw [Nat.testBit_succ,Nat.testBit_succ,show (2*k+1)/2 = k by omega,
          show (2*(2^t-(k+1))+1)/2 = 2^t-(k+1) by omega,Nat.testBit_two_pow_sub_succ hk]
        have hn : ¬ p = p+(j+1) := by omega
        cases k.testBit j <;> simp [hn]
    · have hn : ¬ p = i := by omega
      simp [hi,hn]
  · rw [Nat.testBit_two_pow_mul,Nat.sub_self,Nat.testBit_zero]
    simp

theorem ones_mod {s : ℕ} (hs : 0 < s) (n : ℕ) : ones s (n+1) % 2^s = 1 := by
  rw [ones,Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow hs.ne')

theorem ones_shift {s : ℕ} (hs : 0 < s) (n : ℕ) : ones s (n+1) >>> s = ones s n := by
  rw [ones,Nat.shiftRight_eq_div_pow,Nat.mul_add_div (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (Nat.one_lt_two_pow hs.ne'),add_zero]

theorem land_mod (a b s : ℕ) : (a &&& b) % 2^s = (a % 2^s) &&& (b % 2^s) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_land]
  cases decide (i < s) <;> simp

theorem wipe_step {s : ℕ} (hs : 0 < s) {x p : ℕ} (hx : x < 2^s) (hp : p < s) (n R : ℕ) :
    let c := ((R >>> p) &&& ones s (n+1)) * x
    c % 2^s = (if (R % 2^s).testBit p then x else 0) ∧
      c >>> s = (((R >>> s) >>> p) &&& ones s n) * x := by
  intro c
  let k := (R >>> p) &&& ones s (n+1)
  have h0 : k % 2^s = if (R % 2^s).testBit p then 1 else 0 := by
    rw [land_mod,ones_mod hs,Nat.and_one_is_mod,Nat.testBit_mod_two_pow,decide_eq_true hp,
      Bool.true_and,Nat.mod_mod_of_dvd _ (Dvd.intro_left (2^(s-1)) (by
        rw [← Nat.pow_succ]; congr 1; omega)),Nat.testBit_eq_decide_div_mod_eq,
      Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (R / 2^p) with h | h <;> simp [h]
  have h1 : k >>> s = ((R >>> s) >>> p) &&& ones s n := by
    rw [Nat.shiftRight_and_distrib,ones_shift hs,← Nat.shiftRight_add,← Nat.shiftRight_add,
      Nat.add_comm p s]
  have hk : k = 2^s * (k >>> s) + k % 2^s := by
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_add_mod _ _).symm
  have hb : (k % 2^s) * x = if (R % 2^s).testBit p then x else 0 := by
    rw [h0]; split <;> simp
  have hl : (k % 2^s) * x < 2^s := by
    rw [hb]; split
    · exact hx
    · exact Nat.two_pow_pos _
  have hc : c = 2^s * ((k >>> s) * x) + (k % 2^s) * x := by
    change k * x = _
    rw [← Nat.mul_assoc,← Nat.add_mul,← hk]
  constructor
  · rw [hc,Nat.mul_add_mod,Nat.mod_eq_of_lt hl,hb]
  · rw [hc,Nat.shiftRight_eq_div_pow,Nat.mul_add_div (Nat.two_pow_pos _),Nat.div_eq_of_lt hl,
      add_zero,h1]

theorem digits_wipe {s : ℕ} (hs : 0 < s) {x p : ℕ} (hx : x < 2^s) (hp : p < s) {n N : ℕ}
    (hn : n ≤ N) (R : ℕ) :
    digits s n (R ^^^ (((R >>> p) &&& ones s N) * x)) =
      (digits s n R).map (fun y => if y.testBit p then y ^^^ x else y) := by
  induction n generalizing N R with
  | zero => rfl
  | succ n ih =>
    obtain ⟨N,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
    obtain ⟨h0,h1⟩ := wipe_step hs hx hp N R
    rw [digits,digits,List.map_cons,Nat.xor_mod_two_pow,Nat.shiftRight_xor_distrib,h0,h1,
      ih (Nat.succ_le_succ_iff.mp hn)]
    congr 1
    split <;> simp

theorem span_values_cons (s x : ℕ) (ys : List ℕ) :
    Submodule.span F (values s (x :: ys)) =
      Submodule.span F (values s ys) ⊔ Submodule.span F {unpack s x} := by
  have he : values s (x :: ys) = insert (unpack s x) (values s ys) := by
    ext v
    simp only [values,Set.mem_ofPred_eq,List.mem_cons,or_and_right,exists_or,exists_eq_left,
      Set.mem_insert_iff]
    rw [eq_comm]
  rw [he,Submodule.span_insert,sup_comm]

theorem rank_step {s p x : ℕ} (hp : p < s) (hb : x.testBit p = true) (ys : List ℕ) :
    boundedRank s (x :: ys) =
      boundedRank s (ys.map fun y => if y.testBit p then y ^^^ x else y) + 1 := by
  rw [boundedRank_eq,boundedRank_eq,span_values_cons]
  let zs := ys.map fun y => if y.testBit p then y ^^^ x else y
  let W := Submodule.span F {unpack s x}
  have hx : unpack s x ∈ W := Submodule.subset_span rfl
  have hspan : Submodule.span F (values s ys) ⊔ W = Submodule.span F (values s zs) ⊔ W := by
    apply le_antisymm
    · refine sup_le (Submodule.span_le.mpr ?_) le_sup_right
      rintro v ⟨y,hy,rfl⟩
      have hz : unpack s (if y.testBit p then y ^^^ x else y) ∈
          Submodule.span F (values s zs) ⊔ W :=
        Submodule.mem_sup_left (Submodule.subset_span ⟨_,List.mem_map_of_mem hy,rfl⟩)
      split at hz
      · rw [unpack_xor] at hz
        have hh := Submodule.sub_mem _ hz (Submodule.mem_sup_right hx)
        rwa [add_sub_cancel_right] at hh
      · exact hz
    · refine sup_le (Submodule.span_le.mpr ?_) le_sup_right
      rintro v ⟨z,hz,rfl⟩
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
      have hh : unpack s y ∈ Submodule.span F (values s ys) ⊔ W :=
        Submodule.mem_sup_left (Submodule.subset_span ⟨y,hy,rfl⟩)
      split
      · rw [unpack_xor]
        exact Submodule.add_mem _ hh (Submodule.mem_sup_right hx)
      · exact hh
  have hn : unpack s x ∉ Submodule.span F (values s zs) := by
    let q : Vec s →ₗ[F] F := LinearMap.proj ⟨p,hp⟩
    have hz : Submodule.span F (values s zs) ≤ LinearMap.ker q := by
      apply Submodule.span_le.mpr
      rintro v ⟨z,hz,rfl⟩
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hz
      change (if (if y.testBit p then y ^^^ x else y).testBit p then (1 : F) else 0) = 0
      cases hy : y.testBit p <;> simp [hy,hb]
    intro h
    have hc : (if x.testBit p then (1 : F) else 0) = 0 := hz h
    rw [hb] at hc
    exact one_ne_zero hc
  rw [hspan,Submodule.finrank_sup_span_singleton hn]

/-- Der Rang der ersten `n` Ziffern einer gepackten Matrix. -/
theorem packGo_rank {s : ℕ} (hs : 0 < s) {n N : ℕ} (hn : n ≤ N) (M : ℕ) :
    packGo (ones s N) s (2^s) n M = boundedRank s (digits s n M) := by
  induction n generalizing M with
  | zero => rfl
  | succ n ih =>
    have hm : n ≤ N := (Nat.le_succ n).trans hn
    change Bool.casesOn (motive := fun _ => ℕ) (Nat.beq (M % 2^s) 0)
      (packGo (ones s N) s (2^s) n (wipe (ones s N) (2^s) (M % 2^s) (M >>> s)) + 1)
      (packGo (ones s N) s (2^s) n (M >>> s)) = _
    rw [ih hm,ih hm,digits]
    cases h : Nat.beq (M % 2^s) 0 with
    | true =>
      rw [Nat.beq_eq.mp h]
      change boundedRank s (digits s n (M >>> s)) = _
      rw [boundedRank_eq,boundedRank_eq,span_values_cons,unpack_zero,
        Submodule.span_zero_singleton,sup_bot_eq]
    | false =>
      have hx : M % 2^s ≠ 0 := fun he => Bool.false_ne_true (h.symm.trans (Nat.beq_eq.mpr he))
      have hl : M % 2^s < 2^s := Nat.mod_lt _ (Nat.two_pow_pos _)
      obtain ⟨p,hp,hw,hb⟩ := low_eq hx hl
      rw [rank_step hp hb,← digits_wipe hs hl hp hm]
      change boundedRank s (digits s n ((M >>> s) ^^^
        ((((M >>> s) / low (2^s) (M % 2^s)) &&& ones s N) * (M % 2^s)))) + 1 = _
      rw [hw,← Nat.shiftRight_eq_div_pow]

#print axioms packGo_rank

end Gruppen2048.Binary.Third.Support
