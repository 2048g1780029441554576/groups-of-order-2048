module

public import Gruppen2048.LayerRootRowUnits

/-! Decompose a word by its highest set bit. Multiplication on basis pairs
and on a basis element followed by a shorter word determines the whole map. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Pairing Fast

variable {e : ℕ}

theorem splitHighBit {n m : ℕ} (hm : m < 2^n) :
    2^n + m = (2^n ^^^ m) := by
  have hh := Nat.two_pow_add_eq_or_of_lt hm 1
  rw [mul_one] at hh
  rw [hh]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases he : n = j
  · subst j
    simp [Nat.testBit_lt_two_pow hm]
  · simp [he]

theorem prefixExtension {G : Type} [Monoid G] (f : Vec e → G) (hz : f 0 = 1)
    (hh : ∀ (i : Fin e) (j : Fin (2^e)), j.val < 2^i.val ∨ (∃ l : Fin e, j.val = 2^l.val) →
        f (unit i + unpack e j.val) = f (unit i) * f (unpack e j.val))
    (i : Fin e) (w : Vec e) : f (unit i + w) = f (unit i) * f w := by
  have hpair (a b : Fin e) : f (unit a + unit b) = f (unit a) * f (unit b) := by
    have hu := hh a ⟨2^b.val,Nat.pow_lt_pow_right (by decide) b.isLt⟩ (.inr ⟨b,rfl⟩)
    simpa only [pow_unit] using hu
  have hs (a : Fin e) (x : ℕ) (hx : x < 2^a.val) :
      f (unit a + unpack e x) = f (unit a) * f (unpack e x) :=
    hh a ⟨x,hx.trans (Nat.pow_lt_pow_right (by decide) a.isLt)⟩ (.inl hx)
  obtain ⟨n,rfl⟩ := (unpack_bijective e).2 w
  rcases n with ⟨n,hn⟩
  change f (unit i + unpack e n) = f (unit i) * f (unpack e n)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h0 : n = 0
    · simp [h0,hz]
    let a : Fin e := ⟨n.log2,(Nat.log2_lt h0).mpr hn⟩
    let x := n - 2^a.val
    have ha : 2^a.val ≤ n := Nat.log2_self_le h0
    have hlim : n < 2^a.val * 2 := by rw [← pow_succ]; exact Nat.lt_log2_self
    have hx : x < 2^a.val := by dsimp [x]; omega
    have hd : unpack e n = unit a + unpack e x := by
      have hd' : n = (2^a.val ^^^ x) := by rw [← splitHighBit hx]; exact (Nat.add_sub_of_le ha).symm
      conv_lhs => rw [hd',unpack_xor,pow_unit]
    rcases lt_trichotomy i a with hi|hi|hi
    · have hp : 2^i.val < (2:ℕ)^a.val := Nat.pow_lt_pow_right (by decide) hi
      have hu := hs a _ (Nat.xor_lt_two_pow hp hx)
      rw [unpack_xor,pow_unit] at hu
      have hc : f (unit a) * f (unit i) = f (unit i) * f (unit a) := by
        rw [← hpair,add_comm,hpair]
      rw [hd,add_left_comm,hu,ih x (hx.trans_le ha) ((hx.trans_le ha).trans hn),
          hs a x hx,← mul_assoc,hc,mul_assoc]
    · subst i
      rw [hd,← add_assoc,twice,zero_add,hs a x hx,← mul_assoc,← hpair,twice,hz,one_mul]
    · exact hs i n (lt_of_lt_of_le (show n < 2^(a.val+1) by rw [pow_succ]; exact hlim)
        (Nat.pow_le_pow_right (by decide) (show a.val+1 ≤ i.val from hi)))

#print axioms prefixExtension
end Gruppen2048.Binary.Fourth.Layer
