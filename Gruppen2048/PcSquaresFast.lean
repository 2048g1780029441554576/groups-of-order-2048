module

public import Gruppen2048.PcInvariant

/-!
# Abkürzungen für die Multiplikation von Normalwörtern

Ein Endstück, in dem das Quadrat jedes Erzeugers bis auf den letzten
der nächste Erzeuger ist, beschreibt eine zyklische Gruppe. Dort genügt
Addition modulo der Ordnung. Eine als Identität kodierte Konjugation
erfordert auch außerhalb solcher Endstücke keine Produktauswertung.
-/

@[expose] public section

namespace Gruppen2048.PC
namespace Quick

def cyclicEnd : Code → Bool
  | [] => true
  | r :: rs => (rs.isEmpty || r.sq == 1) && cyclicEnd rs

def fastWith (test : Code → Bool) (op : Code → ℕ → ℕ → ℕ) : Code → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | r :: rs, a, b =>
    if test (r :: rs) then op (r :: rs) a b else
    if a == 0 then b else if b == 0 then a else
    let x := a >>> 1
    let y := b >>> 1
    let u := if a.testBit 0 && !(r.images == (List.range rs.length).map (2 ^ ·)) then
      eval (fastWith test op rs) r.images y else y
    let v := fastWith test op rs x u
    Nat.bit (a.testBit 0 ^^ b.testBit 0)
      (if a.testBit 0 && b.testBit 0 then fastWith test op rs v r.sq else v)

def addCyclic (rs : Code) (a b : ℕ) : ℕ := (a + b) % 2 ^ rs.length
def fast := fastWith cyclicEnd addCyclic

variable {G : Type} [Group G] {rs : Code} {xs : List G}

private theorem word_cyclic (hr : Relations rs xs) (hc : cyclicEnd rs = true) (a : ℕ) :
    word xs a = (word xs 1) ^ a := by
  induction rs generalizing xs a with
  | nil =>
    cases xs with
    | nil => simp [word]
    | cons => contradiction
  | cons r rs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [cyclicEnd, Bool.and_eq_true] at hc
      have hs : word xs 1 = x ^ 2 := by
        rw [hr.2.1]
        have h₀ := hc.1
        rw [Bool.or_eq_true] at h₀
        rcases h₀ with h | h
        · have hl := hr.1.length
          have he : rs = [] := by simpa using h
          have hl' : xs = [] := List.length_eq_zero_iff.mp (by simpa [he] using hl)
          rw [hl']
          rfl
        · rw [beq_iff_eq.mp h]
      have h1 : word (x :: xs) 1 = x := by
        change word xs 0 * x = x
        rw [word_zero, one_mul]
      rw [h1, word, ih hr.1 hc.2, hs, ← pow_mul]
      cases he : a.testBit 0
      · have ht := testBit_zero_toNat a
        rw [he] at ht
        simp only [Bool.toNat_false] at ht
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact congrArg (x ^ ·) (show 2 * (a >>> 1) = a by rw [shr_one_eq]; omega)
      · have ht := testBit_zero_toNat a
        rw [he] at ht
        simp only [Bool.toNat_true] at ht
        simp only [↓reduceIte, ← pow_succ]
        exact congrArg (x ^ ·) (show 2 * (a >>> 1) + 1 = a by rw [shr_one_eq]; omega)

theorem addCyclic_eq (hr : Relations rs xs) (hu : UniqueWords rs xs) (hb : Bounded rs)
    (hc : cyclicEnd rs = true) (a b : ℕ) (ha : a < 2 ^ rs.length) (hb' : b < 2 ^ rs.length) :
    addCyclic rs a b = mul rs a b := by
  apply hu (Nat.mod_lt _ (Nat.two_pow_pos _)) (hb.mul_lt ha hb')
  rw [hr.word_mod_code, hr.word_mul, word_cyclic hr hc (a+b), pow_add,
    word_cyclic hr hc a, word_cyclic hr hc b]

private theorem eval_id (hr : Relations rs xs) (hu : UniqueWords rs xs) (hb : Bounded rs)
    {is : List ℕ} (hi : ∀ a ∈ is, a < 2 ^ rs.length)
    (he : is = (List.range rs.length).map (2 ^ ·)) (a : ℕ) (ha : a < 2 ^ rs.length) :
    eval (mul rs) is a = a := by
  apply hu (hb.eval_lt hi _) ha
  rw [hr.word_eval, he, List.map_map]
  apply congrArg (word · a)
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, hr.length]
  intro i h1 h2
  rw [List.getElem_map, List.getElem_range, Function.comp_apply, word_single xs i h2]

private theorem eval_loop (hb : Bounded rs) {f : ℕ → ℕ → ℕ}
    (hf : ∀ a b, a < 2 ^ rs.length → b < 2 ^ rs.length → f a b = mul rs a b)
    {is : List ℕ} (hi : ∀ a ∈ is, a < 2 ^ rs.length) (a : ℕ) :
    eval f is a = eval (mul rs) is a := by
  induction is generalizing a with
  | nil => rfl
  | cons i is ih =>
    rw [List.forall_mem_cons] at hi
    rw [eval, eval, ih hi.2]
    split
    · exact hf _ _ (hb.eval_lt hi.2 _) hi.1
    · rfl

theorem fastWith_eq {test : Code → Bool} {op : Code → ℕ → ℕ → ℕ}
    (hyp : ∀ {ss : Code} {ys : List G}, Relations ss ys → UniqueWords ss ys →
      Bounded ss → test ss = true → ∀ a b, a < 2 ^ ss.length → b < 2 ^ ss.length →
        op ss a b = mul ss a b)
    (hr : Relations rs xs) (hu : UniqueWords rs xs) (hb : Bounded rs)
    (a b : ℕ) (ha : a < 2 ^ rs.length) (hb' : b < 2 ^ rs.length) :
    fastWith test op rs a b = mul rs a b := by
  induction rs generalizing xs a b with
  | nil => rfl
  | cons r rs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [fastWith]
      split
      next h => exact hyp hr hu hb h a b ha hb'
      split
      next h =>
        have he := prod_eq hb a b ha hb'
        rwa [prod, ite_eq_left h] at he
      split
      next h h' =>
        have he := prod_eq hb a b ha hb'
        rwa [prod, ite_eq_right h, ite_eq_left h'] at he
      have ih' := ih hr.1 hu.tail hb.1
      have hi := hb.2.2.2
      have he :
          (if a.testBit 0 && !(r.images == (List.range rs.length).map (2 ^ ·)) then
            eval (fastWith test op rs) r.images (b >>> 1) else b >>> 1) =
            (if a.testBit 0 then eval (mul rs) r.images (b >>> 1) else b >>> 1) := by
        rw [eval_loop hb.1 ih' hi]
        by_cases hid : r.images = (List.range rs.length).map (2 ^ ·)
        · rw [eval_id hr.1 hu.tail hb.1 hi hid _ (shr_one_lt hb')]
          simp
        · simp [hid]
      let u := if a.testBit 0 then eval (mul rs) r.images (b >>> 1) else b >>> 1
      have hl : u < 2 ^ rs.length := ite_lt_bound (hb.1.eval_lt hi _) (shr_one_lt hb')
      have hv := hb.1.mul_lt (shr_one_lt ha) hl
      dsimp only
      rw [he, ih' _ _ (shr_one_lt ha) hl, ih' _ _ hv hb.2.2.1]
      rfl

theorem fast_eq (hr : Relations rs xs) (hu : UniqueWords rs xs) (hb : Bounded rs)
    (a b : ℕ) (ha : a < 2 ^ rs.length) (hb' : b < 2 ^ rs.length) :
    fast rs a b = mul rs a b :=
  fastWith_eq (fun h => addCyclic_eq h) hr hu hb a b ha hb'

end Quick
end Gruppen2048.PC
