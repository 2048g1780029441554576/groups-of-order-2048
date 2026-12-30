module

public import Gruppen2048.CubicWitnessChain
public import Mathlib.Data.Nat.ModEq

/-! Wahrheitswerte in breiten Zellen einer Zahl: Bitoperationen wirken
zellenweise, und ein Rest liefert alle Spaltensummen auf einmal. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Witness

open Pairing

/-- 2ᵏ Zellen der Breite w mit den Werten f(o),…,f(o+2ᵏ-1). -/
def cells (w : ℕ) (f : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, o => if f o then 1 else 0
  | k+1, o => cells w f k o + cells w f k (o+2^k) * 2^(w*2^k)

theorem cells_sum (w : ℕ) (f : ℕ → Bool) (k o : ℕ) :
    cells w f k o = ∑ t ∈ Finset.range (2^k), (if f (o+t) then 1 else 0) * 2^(w*t) := by
  induction k generalizing o with
  | zero => simp [cells]
  | succ k ih =>
    rw [cells,ih,ih,pow_succ,mul_two,Finset.sum_range_add,Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_assoc,← pow_add,add_assoc,mul_add,add_comm (w*t)]

theorem cells_lt {w : ℕ} (hw : 0 < w) (f : ℕ → Bool) (k o : ℕ) : cells w f k o < 2^(w*2^k) := by
  induction k generalizing o with
  | zero =>
    have : 2^1 ≤ 2^w := Nat.pow_le_pow_right (by decide) hw
    rw [cells,pow_zero,mul_one]
    split <;> omega
  | succ k ih =>
    have h1 := ih o
    have h2 := ih (o+2^k)
    rw [cells,pow_succ,mul_two,mul_add,pow_add]
    calc
      _ < 2^(w*2^k) + cells w f k (o+2^k) * 2^(w*2^k) := Nat.add_lt_add_right h1 _
      _ = (cells w f k (o+2^k) + 1) * 2^(w*2^k) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h2

theorem split_or {a b n : ℕ} (ha : a < 2^n) : a + b*2^n = b <<< n ||| a := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt ha,Nat.shiftLeft_eq,add_comm]

/-- Zellenweise Verknüpfung, durch Bits beschrieben. -/
theorem cells_op {w : ℕ} (hw : 0 < w) (op : ℕ → ℕ → ℕ) (g : Bool → Bool → Bool)
    (hop : ∀ a b i, (op a b).testBit i = g (a.testBit i) (b.testBit i)) (hg : g false false = false)
    (f f' : ℕ → Bool) (k o : ℕ) :
    op (cells w f k o) (cells w f' k o) = cells w (fun t => g (f t) (f' t)) k o := by
  induction k generalizing o with
  | zero =>
    apply Nat.eq_of_testBit_eq
    intro i
    rw [hop,cells,cells,cells]
    rcases i with _ | i
    · cases f o <;> cases f' o <;> simp [hg] <;> cases g _ _ <;> rfl
    · have h (b : Bool) : (if b then 1 else 0 : ℕ).testBit (i+1) = false := by
        cases b <;> simp [Nat.testBit_succ]
      rw [h,h,h,hg]
  | succ k ih =>
    apply Nat.eq_of_testBit_eq
    intro i
    rw [hop,cells,cells,cells,← ih,← ih,split_or (cells_lt hw f k o),
      split_or (cells_lt hw f' k o),split_or (by rw [ih]; exact cells_lt hw _ k o)]
    simp only [Nat.testBit_or,Nat.testBit_shiftLeft,hop]
    by_cases hi : w*2^k ≤ i
    · have hz (f : ℕ → Bool) : (cells w f k o).testBit i = false :=
        Nat.testBit_lt_two_pow ((cells_lt hw f k o).trans_le (Nat.pow_le_pow_right (by decide) hi))
      simp [hz,hi,hg]
    · simp [hi]

theorem cells_xor {w : ℕ} (hw : 0 < w) (f f' : ℕ → Bool) (k o : ℕ) :
    cells w f k o ^^^ cells w f' k o = cells w (fun t => f t ^^ f' t) k o :=
  cells_op hw (· ^^^ ·) xor (fun a b i => Nat.testBit_xor a b i) rfl f f' k o

theorem cells_and {w : ℕ} (hw : 0 < w) (f f' : ℕ → Bool) (k o : ℕ) :
    cells w f k o &&& cells w f' k o = cells w (fun t => f t && f' t) k o :=
  cells_op hw (· &&& ·) and (fun a b i => Nat.testBit_and a b i) rfl f f' k o

theorem cells_or {w : ℕ} (hw : 0 < w) (f f' : ℕ → Bool) (k o : ℕ) :
    cells w f k o ||| cells w f' k o = cells w (fun t => f t || f' t) k o :=
  cells_op hw (· ||| ·) or (fun a b i => Nat.testBit_or a b i) rfl f f' k o

theorem cells_congr {w : ℕ} {f f' : ℕ → Bool} {k o : ℕ} (h : ∀ t < 2^k, f (o+t) = f' (o+t)) :
    cells w f k o = cells w f' k o := by
  rw [cells_sum,cells_sum]
  exact Finset.sum_congr rfl fun t ht => by rw [h t (Finset.mem_range.mp ht)]

theorem cells_false (w k o : ℕ) : cells w (fun _ => false) k o = 0 := by
  rw [cells_sum]
  simp

/-- Lineare Auswahl als Wahrheitswert. -/
def pick {α : Type} (g : α → Bool) : List α → ℕ → Bool
  | [], _ => false
  | a::l, r => (r.testBit 0 && g a) ^^ pick g l (r >>> 1)

theorem apply_cells {α : Type} {w : ℕ} (hw : 0 < w) (g : α → ℕ → Bool) (l : List α) (r k o : ℕ) :
    applyBits (l.map fun a => cells w (g a) k o) r = cells w (fun t => pick (fun a => g a t) l r) k o := by
  induction l generalizing r with
  | nil => exact (cells_false w k o).symm
  | cons a l ih =>
    rw [List.map_cons,applyBits,ih]
    have h : (if r.testBit 0 then cells w (g a) k o else 0) =
        cells w (fun t => r.testBit 0 && g a t) k o := by
      cases r.testBit 0
      · exact (cells_false w k o).symm
      · rfl
    rw [h,cells_xor hw]
    rfl

theorem apply_bit {α : Type} (h : α → ℕ) (l : List α) (r y : ℕ) :
    (applyBits (l.map h) r).testBit y = pick (fun a => (h a).testBit y) l r := by
  induction l generalizing r with
  | nil => simp [applyBits,pick]
  | cons a l ih =>
    rw [List.map_cons,applyBits,Nat.testBit_xor,ih,pick]
    cases r.testBit 0 <;> simp

/-- Oder über eine Liste. -/
def orAll (l : List ℕ) : ℕ := l.foldr (· ||| ·) 0

theorem orAll_cells {α : Type} {w : ℕ} (hw : 0 < w) (g : α → ℕ → Bool) (l : List α) (k o : ℕ) :
    orAll (l.map fun a => cells w (g a) k o) = cells w (fun t => l.any fun a => g a t) k o := by
  induction l with
  | nil => exact (cells_false w k o).symm
  | cons a l ih =>
    change cells w (g a) k o ||| orAll (l.map fun a => cells w (g a) k o) = _
    rw [ih,cells_or hw]
    simp only [List.any_cons]

/-- Spaltensumme. -/
def column (f : ℕ → ℕ → Bool) (N x : ℕ) : ℕ := ∑ u ∈ Finset.range N, if f x u then 1 else 0

theorem modEq_sum {m : ℕ} (s : Finset ℕ) (f g : ℕ → ℕ) (h : ∀ i, f i ≡ g i [MOD m]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [MOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (h a).add ih

/-- Die Zellen (x,u) an der Stelle x+N·u. -/
theorem cells_mod (w n : ℕ) (f : ℕ → ℕ → Bool) :
    cells w (fun t => f (t % 2^n) (t / 2^n)) (n+n) 0 ≡
      ∑ x ∈ Finset.range (2^n), column f (2^n) x * 2^(w*x) [MOD 2^(w*2^n)-1] := by
  have hN := Nat.two_pow_pos n
  rw [cells_sum,pow_add]
  have he : (∑ t ∈ Finset.range (2^n*2^n), (if f ((0+t) % 2^n) ((0+t) / 2^n) then 1 else 0) * 2^(w*t)) =
      ∑ u ∈ Finset.range (2^n), ∑ x ∈ Finset.range (2^n), (if f x u then 1 else 0) * 2^(w*x) * (2^(w*2^n))^u := by
    rw [← Finset.sum_product',Finset.sum_nbij' (fun t => (t / 2^n,t % 2^n)) (fun p => p.2+2^n*p.1)]
    · intro t ht
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (Finset.mem_range.mp ht)),
        Finset.mem_range.mpr (Nat.mod_lt _ hN)⟩
    · intro p hp
      obtain ⟨h1,h2⟩ := Finset.mem_product.mp hp
      rw [Finset.mem_range] at h1 h2 ⊢
      calc
        _ < 2^n + 2^n*p.1 := Nat.add_lt_add_right h2 _
        _ = 2^n*(p.1+1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    · intro t _
      exact Nat.mod_add_div t _
    · intro p hp
      have h2 := Finset.mem_range.mp (Finset.mem_product.mp hp).2
      rw [Nat.add_mul_div_left _ _ hN,Nat.div_eq_of_lt h2,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h2,zero_add]
    · intro t _
      rw [zero_add,mul_assoc,← pow_mul,← pow_add]
      congr 2
      conv_lhs => rw [← Nat.mod_add_div t (2^n)]
      ring
  rw [he,Finset.sum_comm]
  refine modEq_sum _ _ _ fun x => ?_
  rw [column,Finset.sum_mul]
  refine modEq_sum _ _ _ fun u => ?_
  have h1 : 2^(w*2^n) ≡ 1 [MOD 2^(w*2^n)-1] :=
    (Nat.modEq_iff_dvd' (Nat.one_le_two_pow)).mpr dvd_rfl |>.symm
  simpa using (h1.pow u).mul_left ((if f x u then 1 else 0) * 2^(w*x))

theorem digits_lt {B : ℕ} (c : ℕ → ℕ) (hc : ∀ x, c x + 1 < B) (n : ℕ) :
    (∑ x ∈ Finset.range (n+1), c x * B^x) + 1 < B^(n+1) := by
  induction n with
  | zero => simpa using hc 0
  | succ n ih =>
    rw [Finset.sum_range_succ,pow_succ B (n+1)]
    have h := Nat.mul_le_mul_left (B^(n+1)) (show c (n+1) + 1 ≤ B from (hc _).le)
    rw [mul_add,mul_one,mul_comm _ (c (n+1))] at h
    omega

theorem digits_get {B : ℕ} (c : ℕ → ℕ) (hc : ∀ x, c x + 1 < B) (n x : ℕ) (hx : x < n) :
    ((∑ x ∈ Finset.range n, c x * B^x) / B^x) % B = c x := by
  have hB : 0 < B := by have := hc 0; omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt hx
  rw [show x+k+1 = x+(k+1) by ring,Finset.sum_range_add]
  have h1 : (∑ y ∈ Finset.range x, c y * B^y) < B^x := by
    cases x with
    | zero => simp
    | succ x => exact (Nat.lt_succ_self _).trans (digits_lt c hc x)
  have h2 : (∑ y ∈ Finset.range (k+1), c (x+y) * B^(x+y)) =
      B^x * (c x + B * ∑ y ∈ Finset.range k, c (x+(y+1)) * B^y) := by
    rw [Finset.sum_range_succ',Finset.mul_sum,mul_add,Finset.mul_sum,add_comm]
    simp only [add_zero]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun y _ => by rw [pow_add,pow_succ]; ring
  rw [h2,Nat.add_mul_div_left _ _ (pow_pos hB x),Nat.div_eq_of_lt h1,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ((Nat.lt_succ_self _).trans (hc x))]

end Gruppen2048.Binary.Third.Witness
