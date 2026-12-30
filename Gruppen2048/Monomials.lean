module

public import Gruppen2048.Shifts

/-! Die Indizes der Monome, ihre beiden Koordinaten und die
Substitution der binären Ausgangsmatrizen. -/

@[expose] public section

namespace Gruppen2048.Binary

abbrev Places := List (ℕ × ℕ)

variable {m d : ℕ} {ps : Places} {b : BasisChange d} {cols : List ℕ}

abbrev GoodPlaces (d m : ℕ) (ps : Places) :=
  ps.length = m ∧ ps.Nodup ∧ (∀ p ∈ ps, p.1 ≤ p.2 ∧ p.2 < d) ∧ Fintype.card (Pair d) = m

def pairAt (h : GoodPlaces d m ps) (i : Fin m) : Pair d :=
  have hi : i.val < ps.length := h.1.symm ▸ i.isLt
  have ht := h.2.2.1 _ (List.getElem_mem hi)
  ⟨(⟨ps[i.val].1, Nat.lt_of_le_of_lt ht.1 ht.2⟩, ⟨ps[i.val].2, ht.2⟩), ht.1⟩

noncomputable def placesEquiv (h : GoodPlaces d m ps) : Fin m ≃ Pair d :=
  Equiv.ofBijective (pairAt h) (by
    rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fin, h.2.2.2]
    refine ⟨?_,rfl⟩
    intro i j he
    apply Fin.ext
    apply (h.2.1.getElem_inj_iff (hi := h.1.symm ▸ i.isLt) (hj := h.1.symm ▸ j.isLt)).mp
    exact congrArg (fun p : Pair d => (p.val.1.val,p.val.2.val)) he)

theorem places_get (h : GoodPlaces d m ps) (i : Fin m) :
    ps[i.val]! = ((placesEquiv h i).val.1.val, (placesEquiv h i).val.2.val) := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (h.1.symm ▸ i.isLt)]
  rfl

def pack {α : Type} (f : α → Bool) : List α → ℕ
  | [] => 0
  | x :: xs => Nat.bit (f x) (pack f xs)

theorem pack_bit {α : Type} [Inhabited α] (f : α → Bool) {xs : List α} {i : ℕ}
    (hi : i < xs.length) : (pack f xs).testBit i = f xs[i]! := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rw [pack, Nat.testBit_bit_zero, List.getElem!_cons_zero]
    | succ i =>
      rw [pack, Nat.testBit_bit_succ, List.getElem!_cons_succ]
      exact ih (by simpa using hi)

def incidence (d : ℕ) (ps : Places) (f : ℕ × ℕ → ℕ) : List ℕ :=
  (List.range d).map fun i => pack (fun p => decide (f p = i)) ps

def scatter (d : ℕ) (ps : Places) (f : ℕ × ℕ → ℕ) (cols : List ℕ) (i : ℕ) : ℕ :=
  applyBits (incidence d ps f) (pack (fun c : ℕ => c.testBit i) cols)

theorem scatter_apply (h : GoodPlaces d m ps) (hb : Encodes b cols)
    {f : ℕ × ℕ → ℕ} (j : Fin m) (i t : Fin d) (he : f ps[j.val]! = t.val) :
    unpack m (scatter d ps f cols i.val) j = b (unit t) i := by
  have hl : (incidence d ps f).length = d := by simp [incidence]
  rw [scatter, unpack_applyBits hl, Finset.sum_apply, hb.2.2]
  have entry (u : Fin d) : unpack m (incidence d ps f)[u.val]! j =
      if t = u then 1 else 0 := by
    rw [incidence, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
        Option.getD_some, List.getElem_map, List.getElem_range, unpack,
        pack_bit _ (h.1.symm ▸ j.isLt), he]
    simp [Fin.val_inj]
  simp only [Pi.smul_apply, entry, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [unpack, pack_bit _ (hb.1.symm ▸ t.isLt)]
  rfl

def monoBits (d : ℕ) (ps : Places) (cols : List ℕ) (r : ℕ × ℕ) : ℕ :=
  let u := scatter d ps Prod.fst cols
  let v := scatter d ps Prod.snd cols
  (u r.1 &&& v r.2) ^^^ (v r.1 &&& u r.2 &&& pack (fun p => p.1 != p.2) ps)

def substitute (d : ℕ) (ps : Places) (cols : List ℕ) := ps.map (monoBits d ps cols)

theorem unpack_and (n x y : ℕ) (j : Fin n) :
    unpack n (x &&& y) j = unpack n x j * unpack n y j := by
  simp only [unpack, Nat.testBit_and]
  cases x.testBit j.val <;> cases y.testBit j.val <;> decide

theorem substitute_eq (h : GoodPlaces d m ps) (hb : Encodes b cols) (i j : Fin m) :
    unpack m (substitute d ps cols)[i.val]! j =
      transformedMonomial b (placesEquiv h j) (placesEquiv h i) := by
  have hl := scatter_apply h hb (f := Prod.fst) j
  have hr := scatter_apply h hb (f := Prod.snd) j
  have el : ps[j.val]!.1 = (placesEquiv h j).val.1.val := congrArg Prod.fst (places_get h j)
  have er : ps[j.val]!.2 = (placesEquiv h j).val.2.val := congrArg Prod.snd (places_get h j)
  rw [substitute, map_bang _ (h.1.symm ▸ i.isLt), places_get h i]
  simp only [monoBits, unpack_xor, Pi.add_apply, unpack_and, hl _ _ el, hr _ _ er,
    transformedMonomial]
  have off : unpack m (pack (fun p => p.1 != p.2) ps) j =
      if (placesEquiv h j).val.1 = (placesEquiv h j).val.2 then 0 else 1 := by
    rw [unpack, pack_bit _ (h.1.symm ▸ j.isLt), places_get h j]
    simp [Fin.val_inj]
  rw [off]
  split <;> simp_all only [mul_zero, mul_one, add_zero]

end Gruppen2048.Binary
