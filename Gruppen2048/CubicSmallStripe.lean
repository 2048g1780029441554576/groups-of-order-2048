module

public import Gruppen2048.CubicSmallMasks

/-! Each stripe selects precisely the assignments in which a given parameter is set. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Packed

theorem flip_add {i j : ℕ} (h : i.testBit j = false) : i ^^^ 2^j = i + 2^j := by
  have he : Even (i / 2^j) := by
    rw [Nat.even_iff]
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at h
    omega
  calc
    _ = _ := (Nat.mod_add_div (i ^^^ 2^j) (2^j)).symm
    _ = _ := by
      rw [Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero, Nat.xor_div_two_pow,
        Nat.div_self (Nat.two_pow_pos _), Nat.xor_one_of_even he, Nat.mul_add,
        Nat.mul_one, ← add_assoc, Nat.mod_add_div]

theorem stripe_eq {q j : ℕ} (n : ℕ) (hj : j < q) :
    stripe n q j = pack n (2^q) (fun i => (i.testBit j).toNat) := by
  let lo (i : ℕ) := (!i.testBit j).toNat
  let hi (i : ℕ) := (i.testBit j).toNat
  let p := base n ^ (2^j)
  have he : pack n (2^q) lo * p = pack n (2^q) hi := by
    rw [pack, pack, Finset.sum_mul]
    have hb (i : ℕ) (h : i ∈ Finset.range (2^q)) : i ^^^ 2^j ∈ Finset.range (2^q) :=
      Finset.mem_range.mpr (Nat.xor_lt_two_pow (Finset.mem_range.mp h)
        (Nat.pow_lt_pow_right (by decide) hj))
    refine Finset.sum_bij' (fun i _ => i ^^^ 2^j) (fun i _ => i ^^^ 2^j) hb hb
      (fun i _ => by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]) (fun i _ => by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]) ?_
    intro i _
    dsimp only [lo, hi]
    rw [Nat.testBit_xor, Nat.testBit_two_pow_self]
    cases h : i.testBit j with
    | true => simp
    | false => simp [flip_add h, p, pow_add]
  have ho : ones n (2^q) = pack n (2^q) lo * (p+1) := by
    rw [pack_one, mul_add, he, mul_one, pack_add]
    refine pack_congr fun i _ => ?_
    dsimp only [lo, hi]
    cases i.testBit j <;> rfl
  dsimp only [stripe]
  rw [Nat.shiftLeft_eq, one_mul, pow_mul]
  change ones n (2^q) / (p + 1) * p = _
  rw [ho, Nat.mul_div_cancel _ (Nat.succ_pos p)]
  exact he

def atBit (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | j+2 => (i.testBit j).toNat

def atColumn (m i : ℕ) : List ℕ → ℕ
  | [] => 0
  | c::cs => atBit i c + atColumn m i cs * 2^m

theorem cell_eq (n q c : ℕ) (hc : c < q+2) :
    cell n q c = pack n (2^q) (fun i => atBit i c) := by
  match c with
  | 0 => simp [cell, pack, atBit]
  | 1 => exact pack_one n _
  | j+2 => exact stripe_eq n (j := j) (q := q) (by omega)

theorem column_eq (n m q : ℕ) (cs : List ℕ) (hc : ∀ c ∈ cs, c < q+2) :
    column n m q cs = pack n (2^q) (fun i => atColumn m i cs) := by
  induction cs with
  | nil => simp [column, pack, atColumn]
  | cons c cs ih =>
    rw [column, cell_eq _ _ _ (hc _ List.mem_cons_self), Nat.shiftLeft_eq,
      ih (fun x hx => hc x (List.mem_cons_of_mem _ hx)), pack_mul, pack_add]
    rfl

#print axioms column_eq

end Gruppen2048.Binary.Third.Small.Packed
