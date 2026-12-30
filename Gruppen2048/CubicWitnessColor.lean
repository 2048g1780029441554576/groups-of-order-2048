module

public import Gruppen2048.CubicWitnessCells
public import Gruppen2048.CubicWideSeparate

/-! Eine invariante Färbung der Vektoren durch fünf Fasergrößen und ihre
Berechnung mit wenigen Operationen auf langen Zahlen. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Witness

open Pairing Wide

variable {d e m : ℕ} {ps : Places} {s t : Family d e} {rs : List ℕ}

theorem modEq_eq {n a b : ℕ} (h : a = b) : a ≡ b [MOD n] := by rw [h]

/-- Die fünf Bedingungen an die Werte a = q(x+u), b = q(u), c = q(x). -/
def Cond (j : ℕ) (a b c : Vec e) : Prop :=
  match j with
  | 0 => b ≠ c
  | 1 => a + b + c ≠ 0
  | 2 => a ≠ b
  | 3 => c ≠ 0
  | _ => a ≠ 0 ∨ b ≠ 0

noncomputable def amount (s : Family d e) (j : ℕ) (x : Vec d) : ℕ := by
  classical
  exact ∑ u : Vec d, if Cond j (quad s (x+u)) (quad s u) (quad s x) then 1 else 0

noncomputable def shade (s : Family d e) (x : Vec d) : ℕ := by
  classical
  exact (∑ j ∈ Finset.range 5, amount s j x * 2^(7*j)) + if x = 0 then 2^35 else 0

theorem cond_map (Q : Vec e ≃ₗ[F] Vec e) (j : ℕ) (a b c : Vec e) :
    Cond j (Q a) (Q b) (Q c) ↔ Cond j a b c := by
  have h0 (a : Vec e) : Q a = 0 ↔ a = 0 := map_eq_zero_iff Q Q.injective
  unfold Cond
  split <;> simp only [ne_eq,Q.injective.eq_iff,← map_add,h0]

theorem shade_move {P : First d} {Q : Vec e ≃ₗ[F] Vec e} (h : ∀ x, Q (quad s x) = quad t (P x))
    (x : Vec d) : shade t (P x) = shade s x := by
  classical
  have ha (j : ℕ) : amount t j (P x) = amount s j x := by
    unfold amount
    rw [← P.toEquiv.sum_comp]
    refine Finset.sum_congr rfl fun u _ => ?_
    change (if Cond j (quad t (P x+P u)) (quad t (P u)) (quad t (P x)) then 1 else 0) = _
    rw [← map_add,← h,← h,← h]
    exact if_congr (cond_map Q j _ _ _) rfl rfl
  unfold shade
  simp only [ha,map_eq_zero_iff P P.injective]

/-- Invariante eines Zeilenraums: Summe der Kuben der Farben. -/
noncomputable def cubes (s : Family d e) : ℕ := ∑ x : Vec d, shade s x^3

theorem cubes_eq (P : First d) (he : movedSpace P (middleSpace s) = middleSpace t) :
    cubes s = cubes t := by
  obtain ⟨Q,hq⟩ := (middle_match_iff _ _ _).mp he
  unfold cubes
  rw [← P.toEquiv.sum_comp (fun x => shade t x^3)]
  exact Finset.sum_congr rfl fun x _ => congrArg (· ^3) (shade_move hq x).symm

theorem stab_keeps (P : First d) (he : movedSpace P (middleSpace s) = middleSpace s) :
    Keeps (shade s) (quad s) P := by
  obtain ⟨Q,hq⟩ := (middle_match_iff _ _ _).mp he
  exact ⟨shade_move hq,Q,hq⟩

/-- Die Koordinate eines Zellenindex. -/
def monom (p : ℕ × ℕ) (y : ℕ) : Bool := y.testBit p.1 && y.testBit p.2

def cellTable (d : ℕ) (g : ℕ → ℕ → ℕ) (ps : Places) : List ℕ :=
  ps.map fun p => cells 36 (fun t => monom p (g (t % 2^d) (t / 2^d))) (d+d) 0

def tableA (d : ℕ) := cellTable d fun x u => x ^^^ u
def tableB (d : ℕ) := cellTable d fun _ u => u
def tableC (d : ℕ) := cellTable d fun x _ => x

/-- Verknüpfung der drei Wahrheitswerte. -/
def mixBit (j : ℕ) (a b c : Bool) : Bool :=
  match j with
  | 0 => b ^^ c
  | 1 => a ^^ (b ^^ c)
  | 2 => a ^^ b
  | 3 => c
  | _ => a || b

def mix (j a b c : ℕ) : ℕ :=
  match j with
  | 0 => b ^^^ c
  | 1 => a ^^^ (b ^^^ c)
  | 2 => a ^^^ b
  | 3 => c
  | _ => a ||| b

def layer (A B C rs : List ℕ) (j : ℕ) : ℕ :=
  orAll (rs.map fun r => mix j (applyBits A r) (applyBits B r) (applyBits C r))

/-- Alle Farben in einer Zahl. -/
def code (d : ℕ) (A B C rs : List ℕ) : ℕ :=
  (layer A B C rs 0 + layer A B C rs 1 * 2^7 + layer A B C rs 2 * 2^14 + layer A B C rs 3 * 2^21 +
    layer A B C rs 4 * 2^28) % (2^(36*2^d)-1) + 2^35

def shadeOf (c x : ℕ) : ℕ := (c >>> (36*x)) % 2^36

/-- Der Wert der Zeile r an der Stelle y. -/
def value (d : ℕ) (ps : Places) (r y : ℕ) : Bool := (applyBits (evalTable d ps) r).testBit y

theorem pick_congr {α : Type} {g g' : α → Bool} {l : List α} (h : ∀ a ∈ l, g a = g' a) (r : ℕ) :
    pick g l r = pick g' l r := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih => rw [pick,pick,h a List.mem_cons_self,ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem value_pick (ps : Places) (r : ℕ) {y : ℕ} (hy : y < 2^d) :
    value d ps r y = pick (fun p => monom p y) ps r := by
  rw [value,evalTable,apply_bit]
  refine pick_congr (fun p _ => ?_) r
  rw [pack_bit _ (by rwa [List.length_range])]
  have heq : (List.range (2^d))[y]! = y := by
    rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem (by rwa [List.length_range])]
    simp
  rw [heq,monom]

theorem table_value (g : ℕ → ℕ → ℕ) (hg : ∀ x < 2^d, ∀ u < 2^d, g x u < 2^d) (ps : Places) (r : ℕ) :
    applyBits (cellTable d g ps) r =
      cells 36 (fun t => value d ps r (g (t % 2^d) (t / 2^d))) (d+d) 0 := by
  rw [cellTable,apply_cells (by decide)]
  refine cells_congr fun t ht => ?_
  rw [zero_add]
  rw [pow_add] at ht
  exact (value_pick ps r (hg _ (Nat.mod_lt _ (Nat.two_pow_pos d)) _ (Nat.div_lt_of_lt_mul ht))).symm

theorem layer_cells (ps : Places) (rs : List ℕ) (j : ℕ) :
    layer (tableA d ps) (tableB d ps) (tableC d ps) rs j =
      cells 36 (fun t => (fun x u => rs.any fun r => mixBit j (value d ps r (x ^^^ u))
        (value d ps r u) (value d ps r x)) (t % 2^d) (t / 2^d)) (d+d) 0 := by
  have h36 : 0 < 36 := by decide
  rw [layer,← orAll_cells h36]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  rw [tableA,tableB,tableC,table_value _ (fun x hx u hu => Nat.xor_lt_two_pow hx hu),
    table_value _ (fun x hx u hu => hu),table_value _ (fun x hx u hu => hx)]
  unfold mix mixBit
  split <;> simp only [cells_xor h36,cells_or h36]

theorem quad_value (hp : GoodPlaces d m ps) (hr : SolveRows hp s rs) {y : ℕ} (hy : y < 2^d)
    (k : Fin e) : quad s (unpack d y) k = bitField (value d ps rs[k.val]! y) := by
  rw [← evalWord_eq hp hr hy,unpack,evalWord,pack_bit _ (hr.1.symm ▸ k.isLt : k.val < rs.length)]
  rfl

theorem any_rows (hl : rs.length = e) (f : ℕ → Bool) :
    rs.any f = true ↔ ∃ k : Fin e, f rs[k.val]! = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨r,hr,h⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
    refine ⟨⟨i,hl ▸ hi⟩,?_⟩
    rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact h
  · rintro ⟨k,h⟩
    have hi : k.val < rs.length := hl.symm ▸ k.isLt
    refine ⟨_,?_,h⟩
    rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi

theorem cond_value (hp : GoodPlaces d m ps) (hr : SolveRows hp s rs) (j : ℕ) {x u : ℕ}
    (hx : x < 2^d) (hu : u < 2^d) :
    (rs.any fun r => mixBit j (value d ps r (x ^^^ u)) (value d ps r u) (value d ps r x)) = true ↔
      Cond j (quad s (unpack d x + unpack d u)) (quad s (unpack d u)) (quad s (unpack d x)) := by
  have h1 : ∀ a b c : Bool, ((b ^^ c) = true ↔ bitField b ≠ bitField c) ∧
      ((a ^^ (b ^^ c)) = true ↔ bitField a + bitField b + bitField c ≠ 0) ∧
      (c = true ↔ bitField c ≠ 0) := by decide
  rw [any_rows hr.1,← unpack_xor]
  have hq {y : ℕ} (hy : y < 2^d) := quad_value hp hr hy
  have hxu := Nat.xor_lt_two_pow hx hu
  unfold Cond mixBit
  split
  · simp only [ne_eq,funext_iff,not_forall,hq hu,hq hx,(h1 false _ _).1]
  · simp only [ne_eq,funext_iff,not_forall,Pi.add_apply,Pi.zero_apply,hq hu,hq hx,hq hxu,(h1 _ _ _).2.1]
  · simp only [ne_eq,funext_iff,not_forall,hq hu,hq hxu,(h1 false _ _).1]
  · simp only [ne_eq,funext_iff,not_forall,Pi.zero_apply,hq hx,← (h1 false false _).2.2]
  · simp only [ne_eq,funext_iff,not_forall,Pi.zero_apply,hq hu,hq hxu,← (h1 false false _).2.2,
      Bool.or_eq_true,exists_or]

theorem column_amount (hp : GoodPlaces d m ps) (hr : SolveRows hp s rs) (j : ℕ) {x : ℕ} (hx : x < 2^d) :
    column (fun x u => rs.any fun r => mixBit j (value d ps r (x ^^^ u)) (value d ps r u)
      (value d ps r x)) (2^d) x = amount s j (unpack d x) := by
  classical
  rw [amount,unpack_sum,← sum_range_list,column]
  refine Finset.sum_congr rfl fun u hu => ?_
  exact if_congr (cond_value hp hr j hx (Finset.mem_range.mp hu)) rfl rfl

theorem amount_le (s : Family d e) (j : ℕ) (x : Vec d) : amount s j x ≤ 2^d := by
  classical
  rw [amount]
  refine (Finset.sum_le_card_nsmul _ _ 1 fun u _ => by split <;> omega).trans ?_
  rw [Finset.card_univ,vec_card]
  simp

theorem code_shade (hp : GoodPlaces d m ps) (hr : SolveRows hp s rs) (hd : d ≤ 6) {x : ℕ} (hx : x < 2^d) :
    shadeOf (code d (tableA d ps) (tableB d ps) (tableC d ps) rs) x = shade s (unpack d x) := by
  classical
  let c : ℕ → ℕ := fun x => ∑ j ∈ Finset.range 5, amount s j (unpack d x) * 2^(7*j)
  have h64 : 2^d ≤ 64 := Nat.pow_le_pow_right (n := 2) (by decide) hd
  have hc (x : ℕ) : c x + 2 < 2^35 := by
    have h (j : ℕ) := (amount_le s j (unpack d x)).trans h64
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    simp only [c,Finset.sum_range_succ,Finset.sum_range_zero]
    omega
  have hsum : ∑ x ∈ Finset.range (2^d), c x * 2^(36*x) < 2^(36*2^d)-1 := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.two_pow_pos d).ne'
    have := digits_lt (B := 2^36) c (fun x => by have := hc x; omega) n
    simp only [← pow_mul] at this
    rw [hn]
    exact Nat.lt_sub_of_add_lt this
  have hmod : (layer (tableA d ps) (tableB d ps) (tableC d ps) rs 0 +
      layer (tableA d ps) (tableB d ps) (tableC d ps) rs 1 * 2^7 +
      layer (tableA d ps) (tableB d ps) (tableC d ps) rs 2 * 2^14 +
      layer (tableA d ps) (tableB d ps) (tableC d ps) rs 3 * 2^21 +
      layer (tableA d ps) (tableB d ps) (tableC d ps) rs 4 * 2^28) % (2^(36*2^d)-1) =
        ∑ x ∈ Finset.range (2^d), c x * 2^(36*x) := by
    rw [← Nat.mod_eq_of_lt hsum]
    have h (j : ℕ) : layer (tableA d ps) (tableB d ps) (tableC d ps) rs j ≡
        ∑ x ∈ Finset.range (2^d), amount s j (unpack d x) * 2^(36*x) [MOD 2^(36*2^d)-1] := by
      rw [layer_cells]
      refine (cells_mod 36 d (fun x u => rs.any fun r => mixBit j (value d ps r (x ^^^ u))
        (value d ps r u) (value d ps r x))).trans (modEq_eq ?_)
      exact Finset.sum_congr rfl fun x hx => by
        rw [column_amount hp hr j (Finset.mem_range.mp hx)]
    have hh := ((((h 0).add ((h 1).mul_right (2^7))).add ((h 2).mul_right (2^14))).add
      ((h 3).mul_right (2^21))).add ((h 4).mul_right (2^28))
    refine hh.trans (modEq_eq ?_)
    rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [c,Finset.sum_range_succ,Finset.sum_range_zero]
    ring
  let c' : ℕ → ℕ := fun x => c x + if x = 0 then 2^35 else 0
  have hz : ∑ x ∈ Finset.range (2^d), c' x * (2^36)^x =
      (∑ x ∈ Finset.range (2^d), c x * 2^(36*x)) + 2^35 := by
    simp only [c',add_mul,Finset.sum_add_distrib,← pow_mul]
    congr 1
    rw [Finset.sum_eq_single 0]
    · simp
    · intro x _ h
      rw [ite_eq_right h,zero_mul]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.two_pow_pos d)) h
  rw [shadeOf,code,hmod,← hz,Nat.shiftRight_eq_div_pow,pow_mul,digits_get c' (fun x => by
    have := hc x
    simp only [c']
    split <;> omega) _ x hx]
  have h0 : unpack d x = 0 ↔ x = 0 := by
    rw [← unpack_zero d]
    exact ⟨unpack_inj hx (Nat.two_pow_pos _),congrArg _⟩
  rw [shade]
  simp only [c',c,h0]

end Gruppen2048.Binary.Third.Witness
