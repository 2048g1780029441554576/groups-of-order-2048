module

public import Gruppen2048.PcDoubleLast
public import Gruppen2048.PcIsos

/-!
# Ausführbarer Test für zwei verschiedene nichttriviale Werte

Die Rechtsdivision löst c·b = a zeilenweise. Das erste Bit von c steht
durch die Parität fest. Im Restwort genügt eine weitere Rechtsdivision,
bei der gegebenenfalls das Konjugationsbild und das Quadrat der aktuellen
Zeile in den Divisor aufgenommen werden.
-/

@[expose] public section

namespace Gruppen2048.PC

open scoped commutatorElement

namespace DoubleProbe

/-- Direktes Lösen von c·b = a in Normalwörtern. -/
def rightDiv : Code → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | r :: rs, a, b =>
    let q := a.testBit 0 ^^ b.testBit 0
    let y := b >>> 1
    let z := if q then eval (mul rs) r.images y else y
    let t := if q && b.testBit 0 then mul rs z r.sq else z
    Nat.bit q (rightDiv rs (a >>> 1) t)

/-- Der Kommutator ist der Rechtsquotient von ab und ba. -/
def comm (rs : Code) (a b : ℕ) : ℕ :=
  let ab := mul rs a b
  let ba := mul rs b a
  if ab == ba then 0 else rightDiv rs ab ba

def values (i j : ℕ) (rs : Code) : List ℕ :=
  let a := 2 ^ i
  let b := 2 ^ j
  let gens := (List.range rs.length).map (2 ^ ·)
  mul rs a a :: mul rs b b :: (gens.map (comm rs a) ++ gens.map (comm rs b))

/-- Nach dem ersten Treffer genügt ein einziger weiterer Durchlauf. -/
def distinct (l : List ℕ) : Bool :=
  match l.find? (· != 0) with
  | none => false
  | some a => l.any (fun b => b != 0 && b != a)

variable {G : Type} [Group G] {xs : List G} {rs : Code}

theorem rightDiv_lt (rs : Code) (a b : ℕ) : rightDiv rs a b < 2 ^ rs.length := by
  induction rs generalizing a b with
  | nil => exact Nat.two_pow_pos _
  | cons r rs ih => exact bit_lt_pow_succ (ih _ _)

theorem word_rightDiv (hr : Relations rs xs) (a b : ℕ) :
    word xs (rightDiv rs a b) = word xs a / word xs b := by
  apply eq_div_iff_mul_eq'.mpr
  induction rs generalizing xs a b with
  | nil =>
    cases xs with
    | nil => exact one_mul _
    | cons => contradiction
  | cons r rs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      have ih' := ih hr.1
      rw [← hr.word_mul]
      cases ha : a.testBit 0 <;> cases hb : b.testBit 0 <;>
        simp only [rightDiv,mul,testBit_zero_of_bit,shr_one_bit,ha,hb,
          Bool.xor_false,Bool.xor_true,Bool.not_false,
          Bool.not_true,Bool.true_and,Bool.false_and,Bool.false_eq_true,↓reduceIte,
          word,hr.1.word_mul,ih']
      rw [mul_assoc,← hr.1.word_mul,ih']

theorem comm_lt (rs : Code) (a b : ℕ) : comm rs a b < 2 ^ rs.length := by
  unfold comm
  exact ite_lt_bound (Nat.two_pow_pos _) (rightDiv_lt ..)

theorem word_comm (hr : Relations rs xs) (a b : ℕ) :
    word xs (comm rs a b) = ⁅word xs a,word xs b⁆ := by
  unfold comm
  dsimp only
  split
  next h =>
    rw [word_zero,eq_comm,commutatorElement_eq_one_iff_mul_comm,← hr.word_mul,← hr.word_mul,
      beq_iff_eq.mp h]
  rw [word_rightDiv hr,hr.word_mul,hr.word_mul,div_eq_mul_inv,mul_inv_rev,commutatorElement_def,
    mul_assoc (word xs a * word xs b)]

theorem values_lt (hb : Bounded rs) (i j : ℕ) (hi : i < rs.length) (hj : j < rs.length) :
    ∀ a ∈ values i j rs, a < 2 ^ rs.length := by
  have ha := Nat.pow_lt_pow_right (by decide : 1 < 2) hi
  have hb' := Nat.pow_lt_pow_right (by decide : 1 < 2) hj
  simp only [values,List.forall_mem_cons,List.forall_mem_append,List.forall_mem_map]
  exact ⟨hb.mul_lt ha ha,hb.mul_lt hb' hb',fun _ _ => comm_lt ..,fun _ _ => comm_lt ..⟩

theorem word_values (hr : Relations rs xs) (i j : ℕ) (hi : i < xs.length) (hj : j < xs.length) :
    (values i j rs).map (word xs) = doubleValues xs xs[i] xs[j] := by
  have h (k : ℕ) (hk : k < xs.length) :
      (((List.range rs.length).map (2 ^ ·)).map (comm rs (2 ^ k))).map (word xs) =
        xs.map (fun x => ⁅xs[k],x⁆) := by
    conv => rhs; arg 2; rw [← hr.map_word_two_pow]
    simp only [List.map_map,Function.comp_def,word_comm hr,word_single xs k hk]
  simp only [values,List.map_cons,List.map_append,doubleValues,h i hi,h j hj,
    hr.word_mul,word_single xs i hi,word_single xs j hj,pow_two]

theorem distinct_iff (hp : Presents rs xs) (l : List ℕ) (hl : ∀ a ∈ l, a < 2 ^ rs.length) :
    distinct l = true ↔ twoFound (l.map (word xs)) := by
  have h0 {a : ℕ} (ha : a ∈ l) : word xs a ≠ 1 ↔ a ≠ 0 := by
    exact not_congr ⟨hp.eq_zero_of_word_eq_one (hl a ha),fun h => h ▸ word_zero _⟩
  have he {a b : ℕ} (ha : a ∈ l) (hb : b ∈ l) : word xs a ≠ word xs b ↔ a ≠ b :=
    not_congr ⟨hp.unique (hl a ha) (hl b hb),congrArg (word xs)⟩
  unfold distinct
  cases h : l.find? (· != 0) with
  | none =>
    have hnone := List.find?_eq_none.mp h
    constructor
    · intro hfalse; contradiction
    · rintro ⟨x,hx,_,_,hx1,_⟩
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      exact False.elim (hnone a ha (bne_iff_ne.mpr ((h0 ha).mp hx1)))
  | some a =>
    have ha := List.mem_of_find?_eq_some h
    have ha0 : a ≠ 0 := by simpa using List.find?_some h
    simp only [List.any_eq_true,Bool.and_eq_true,bne_iff_ne]
    constructor
    · rintro ⟨b,hb,hb0,hba⟩
      exact ⟨_,List.mem_map_of_mem hb,_,List.mem_map_of_mem ha,
        (h0 hb).mpr hb0,(h0 ha).mpr ha0,(he hb ha).mpr hba⟩
    · rintro ⟨x,hx,y,hy,hx1,hy1,hxy⟩
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hy
      by_cases hba : b = a
      · subst b
        exact ⟨c,hc,(h0 hc).mp hy1,Ne.symm ((he hb hc).mp hxy)⟩
      · exact ⟨b,hb,(h0 hb).mp hx1,hba⟩

end DoubleProbe

def doubleProbe (i j : ℕ) (rs : Code) : Bool :=
  DoubleProbe.distinct (DoubleProbe.values i j rs)

theorem Presents.doubleProbe_iff {G : Type} [Group G] {xs : List G} {rs : Code}
    (hp : Presents rs xs) (hb : Bounded rs) (i j : ℕ) (hi : i < xs.length) (hj : j < xs.length) :
    doubleProbe i j rs = true ↔ twoFound (doubleValues xs xs[i] xs[j]) := by
  have hi' : i < rs.length := by rwa [← hp.rels.length]
  have hj' : j < rs.length := by rwa [← hp.rels.length]
  rw [doubleProbe,DoubleProbe.distinct_iff hp _ (DoubleProbe.values_lt hb i j hi' hj'),
    DoubleProbe.word_values hp.rels i j hi hj]

end Gruppen2048.PC
