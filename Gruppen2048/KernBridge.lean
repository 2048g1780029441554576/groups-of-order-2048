module

public import Gruppen2048.KernTestData
public import Gruppen2048.Bits
public import Gruppen2048.Distribution

/-!
# Von den gepackten Spalten zum Gleichungsoperator

Der Ausgangskoeffizient eines Monoms p in Komponente i erhält die Nummer
i · m + p. Seine Bildspalte besteht aus zwei Summanden. Der erste enthält
die i-te Spalte des Zielraumwechsels in den Positionen des Monoms p.
Der zweite enthält die substituierten Monomkoeffizienten innerhalb des
Blocks i. Über dem Zweierkörper ist die Differenz beider Summanden XOR.
-/

@[expose] public section

namespace Gruppen2048.Binary

namespace KernBridge

variable {d k m : ℕ}

private theorem from_zip {xs : List ℕ} (hl : xs.length = m) (i : Fin m) :
    (xs[i.val]!, i.val) ∈ xs.zipIdx := by
  have hi : i.val < xs.length := hl.symm ▸ i.isLt
  have hi' : i.val < (xs.zipIdx 0).length := by rwa [List.length_zipIdx]
  have h := List.getElem_mem hi'
  rw [List.getElem_zipIdx, Nat.zero_add] at h
  simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi] using h

private theorem to_zip {xs : List ℕ} (hl : xs.length = m) {v : ℕ × ℕ}
    (hv : v ∈ xs.zipIdx) : ∃ i : Fin m, v = (xs[i.val]!, i.val) := by
  obtain ⟨x, i⟩ := v
  obtain ⟨_, hi, hx⟩ := List.mem_zipIdx hv
  have hlt : i < xs.length := by simpa using hi
  refine ⟨⟨i, hl ▸ hlt⟩, ?_⟩
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt, hx]

private def col (m : ℕ) (s t : List ℕ) (i : Fin k) (p : Fin m) :=
  (t[i.val]! <<< p.val) ^^^ (s[p.val]! <<< (i.val*m))

private theorem mem_system {s t : List ℕ} (hs : s.length = m) (ht : t.length = k) (x : ℕ) :
    x ∈ system m s t ↔ ∃ (i : Fin k) (p : Fin m), col m s t i p = x := by
  rw [system, List.mem_flatMap]
  constructor
  · rintro ⟨u, hu, h⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    obtain ⟨i,rfl⟩ := to_zip ht hu
    obtain ⟨p,rfl⟩ := to_zip hs hv
    exact ⟨i,p,rfl⟩
  · rintro ⟨i,p,rfl⟩
    exact ⟨_, from_zip ht i, List.mem_map.mpr ⟨_, from_zip hs p, rfl⟩⟩

private theorem shifted_bound {x i a b : ℕ} (hx : x < 2 ^ a) (hi : a + i ≤ b) :
    x <<< i < 2 ^ b := by
  rw [Nat.shiftLeft_eq]
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
  rw [pow_add]
  exact Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos _)

private theorem col_bound {s t : List ℕ} (hs : s.length = m) (ht : t.length = k)
    (hsb : ∀ x ∈ s, x < 2 ^ m) (htb : ∀ x ∈ t, x < 2 ^ (m*(k-1)+1))
    (i : Fin k) (p : Fin m) : col m s t i p < 2 ^ (k*m) := by
  have hs' : p.val < s.length := hs.symm ▸ p.isLt
  have ht' : i.val < t.length := ht.symm ▸ i.isLt
  unfold col
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
    List.getElem?_eq_getElem ht', List.getElem?_eq_getElem hs']
  apply Nat.xor_lt_two_pow
  · apply shifted_bound (htb _ (List.getElem_mem ht'))
    have he : m * (k - 1) + m = k * m := by
      rw [← Nat.mul_succ, show (k - 1).succ = k by omega, mul_comm]
    omega
  · apply shifted_bound (hsb _ (List.getElem_mem hs'))
    have h := Nat.mul_le_mul_right m i.isLt
    rw [Nat.succ_mul] at h
    omega

private theorem shift_block {x : ℕ} (hx : x < 2 ^ m) (i j : Fin k) (z : Fin m) :
    unpack (k*m) (x <<< (i.val*m)) (finProdFinEquiv (j,z)) =
      if i = j then unpack m x z else 0 := by
  rw [unpack, Nat.testBit_shiftLeft, finProdFinEquiv_apply_val]
  dsimp only
  rw [mul_comm m j.val]
  rcases lt_trichotomy i.val j.val with h | h | h
  · have hi := Nat.mul_le_mul_right m h
    rw [Nat.succ_mul] at hi
    have hu : m ≤ z.val + j.val*m - i.val*m := by omega
    have hbit := Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) hu))
    rw [hbit, Bool.and_false, ite_eq_right (show i ≠ j from fun he => h.ne (congrArg Fin.val he))]
    rfl
  · have he : i = j := Fin.ext h
    subst j
    rw [Nat.add_sub_cancel, decide_eq_true (by omega), Bool.true_and, ite_eq_left rfl]
    rfl
  · have hi := Nat.mul_le_mul_right m h
    rw [Nat.succ_mul] at hi
    have hn : ¬ z.val + j.val*m ≥ i.val*m := by omega
    rw [decide_eq_false hn, Bool.false_and,
      ite_eq_right (show i ≠ j from fun he => h.ne (congrArg Fin.val he.symm))]
    rfl

private theorem shift_spread {x : ℕ} (u : Vec k)
    (hx : ∀ (j : Fin k) (z : Fin m),
      unpack (k*m) x (finProdFinEquiv (j,z)) = if z.val = 0 then u j else 0)
    (p : Fin m) (j : Fin k) (z : Fin m) :
    unpack (k*m) (x <<< p.val) (finProdFinEquiv (j,z)) = if p = z then u j else 0 := by
  let w := finProdFinEquiv (j,z)
  have hw : w.val = z.val + m*j.val := finProdFinEquiv_apply_val _
  change (if (x <<< p.val).testBit w.val then (1 : F) else 0) = _
  rw [Nat.testBit_shiftLeft]
  by_cases h : w.val ≥ p.val
  · rw [decide_eq_true h, Bool.true_and]
    let r : Fin (k*m) := ⟨w.val - p.val, lt_of_le_of_lt (Nat.sub_le _ _) w.isLt⟩
    change unpack (k*m) x r = _
    obtain ⟨⟨j',z'⟩, hpos⟩ := finProdFinEquiv.surjective r
    have hv : z'.val + m * j'.val = w.val - p.val :=
      (finProdFinEquiv_apply_val _).symm.trans (congrArg Fin.val hpos)
    rw [← hpos, hx]
    by_cases hz : z'.val = 0
    · have he : finProdFinEquiv (j',p) = finProdFinEquiv (j,z) := by
        apply Fin.ext
        rw [finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
        dsimp only
        omega
      obtain ⟨hj,hp⟩ := Prod.mk.inj (finProdFinEquiv.injective he)
      rw [ite_eq_left hz, ite_eq_left hp, hj]
    · have hp : p ≠ z := by
        intro he
        let z0 : Fin m := ⟨0,Nat.zero_lt_of_lt p.isLt⟩
        have h0 : finProdFinEquiv (j,z0) = r := by
          apply Fin.ext
          rw [finProdFinEquiv_apply_val]
          change 0 + m*j.val = w.val - p.val
          rw [he, hw, Nat.add_sub_cancel_left, zero_add]
        have heq := (Prod.mk.inj (finProdFinEquiv.injective (hpos.trans h0.symm))).2
        exact hz (congrArg Fin.val heq)
      rw [ite_eq_right hz, ite_eq_right hp]
  · have hp : p ≠ z := by
      intro he
      simp only [he, hw] at h
      omega
    rw [decide_eq_false h, Bool.false_and, ite_eq_right hp]
    rfl

private def flatten (pe : Fin m ≃ Pair d) : (Pair d → Vec k) →ₗ[F] Vec (k*m) where
  toFun c w := c (pe (finProdFinEquiv.symm w).2) (finProdFinEquiv.symm w).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem flatten_apply (pe : Fin m ≃ Pair d) (c : Pair d → Vec k) (j : Fin k) (z : Fin m) :
    flatten pe c (finProdFinEquiv (j,z)) = c (pe z) j := by
  change c (pe (finProdFinEquiv.symm (finProdFinEquiv (j,z))).2)
    (finProdFinEquiv.symm (finProdFinEquiv (j,z))).1 = _
  rw [Equiv.symm_apply_apply]

private theorem flatten_injective (pe : Fin m ≃ Pair d) :
    Function.Injective (flatten (k := k) pe) := by
  intro c c' h
  funext r j
  obtain ⟨z,rfl⟩ := pe.surjective r
  rw [← flatten_apply pe c j z, ← flatten_apply pe c' j z, h]

private def atom (p : Pair d) (i : Fin k) : Pair d → Vec k :=
  fun r => if p = r then unit i else 0

private theorem expansion (c : Pair d → Vec k) :
    c = ∑ p : Pair d, ∑ i : Fin k, c p i • atom p i := by
  funext r
  rw [Finset.sum_apply, Finset.sum_eq_single r]
  · simp [Finset.sum_apply, atom, vec_units]
  · intro p _ hp
    simp [Finset.sum_apply, atom, hp]
  · simp

private theorem atom_entry (b : BasisChange d) (a : BasisChange k) (pe : Fin m ≃ Pair d)
    (i j : Fin k) (p z : Fin m) :
    flatten pe (constraintMap b a (atom (pe p) i)) (finProdFinEquiv (j,z)) =
      (if p = z then a (unit i) j else 0) +
      (if i = j then transformedMonomial b (pe z) (pe p) else 0) := by
  rw [flatten_apply, constraintMap_column, Pi.sub_apply]
  have hsum : (∑ r : Pair d, transformedMonomial b (pe z) r • atom (pe p) i r) =
      transformedMonomial b (pe z) (pe p) • unit i := by
    rw [Finset.sum_eq_single (pe p)]
    · simp [atom]
    · intro r _ hr
      simp [atom, hr.symm]
    · simp
  have hsub : ∀ x y : F, x - y = x + y := by decide
  rw [hsum, hsub, Pi.smul_apply, smul_eq_mul]
  have hu : a (atom (pe p) i (pe z)) j = if p = z then a (unit i) j else 0 := by
    by_cases h : p = z <;> simp [h, atom]
  rw [hu]
  by_cases h : i = j <;> simp [unit, h]

private theorem constraint_range (b : BasisChange d) (a : BasisChange k)
    (pe : Fin m ≃ Pair d) (s t : List ℕ) (hslen : s.length = m) (htlen : t.length = k)
    (hsb : ∀ x ∈ s, x < 2 ^ m)
    (hs : ∀ i j : Fin m, unpack m s[i.val]! j = transformedMonomial b (pe j) (pe i))
    (ht : ∀ i j : Fin k, ∀ z : Fin m, unpack (k*m) t[i.val]! (finProdFinEquiv (j,z)) =
      if z.val = 0 then a (unit i) j else 0) :
    Submodule.span F {v | v ∈ (system m s t).map (unpack (k*m))} =
      LinearMap.range ((flatten pe).comp (constraintMap b a)) := by
  let f := (flatten pe).comp (constraintMap b a)
  have he (i : Fin k) (p : Fin m) : f (atom (pe p) i) = unpack (k*m) (col m s t i p) := by
    have hp : p.val < s.length := hslen.symm ▸ p.isLt
    have hbp : s[p.val]! < 2 ^ m := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hp]
      exact hsb _ (List.getElem_mem hp)
    funext w
    obtain ⟨⟨j,z⟩,rfl⟩ := finProdFinEquiv.surjective w
    rw [col, unpack_xor, Pi.add_apply, shift_block hbp, shift_spread (a (unit i)) (ht i),
      hs, LinearMap.comp_apply, atom_entry]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    obtain ⟨i,p,rfl⟩ := (mem_system hslen htlen x).mp hx
    exact ⟨atom (pe p) i, he i p⟩
  · rintro _ ⟨c,rfl⟩
    change f c ∈ _
    rw [expansion c, map_sum]
    apply Submodule.sum_mem
    intro r _
    rw [map_sum]
    apply Submodule.sum_mem
    intro i _
    obtain ⟨p,rfl⟩ := pe.surjective r
    rw [map_smul, he]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact List.mem_map.mpr ⟨_, (mem_system hslen htlen _).mpr ⟨i,p,rfl⟩, rfl⟩

end KernBridge

open KernBridge in
/-- Der berechnete Dimensionsverlust ist genau die Kerndimension der
Fixpunktgleichung für die beiden Basiswechsel. -/
theorem system_nullity {d k m : ℕ} (b : BasisChange d) (a : BasisChange k)
    (pe : Fin m ≃ Pair d) (s t : List ℕ) (hslen : s.length = m) (htlen : t.length = k)
    (hsb : ∀ x ∈ s, x < 2 ^ m) (htb : ∀ x ∈ t, x < 2 ^ (m*(k-1)+1))
    (hs : ∀ i j : Fin m, unpack m s[i.val]! j = transformedMonomial b (pe j) (pe i))
    (ht : ∀ i j : Fin k, ∀ z : Fin m, unpack (k*m) t[i.val]! (finProdFinEquiv (j,z)) =
      if z.val = 0 then a (unit i) j else 0) :
    m*k - bitRank (system m s t) = nullity (b,a) := by
  have hcols (x) (hx : x ∈ system m s t) : x < 2 ^ (k*m) := by
    obtain ⟨i,p,rfl⟩ := (mem_system hslen htlen x).mp hx
    exact col_bound hslen htlen hsb htb i p
  let f := (flatten pe).comp (constraintMap b a)
  have he : LinearMap.ker f = LinearMap.ker (constraintMap b a) := by
    ext c
    rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.comp_apply,
      ← (flatten_injective pe).eq_iff (a := constraintMap b a c) (b := 0), map_zero]
  have hr := f.finrank_range_add_finrank_ker
  have hd : Module.finrank F (Pair d → Vec k) = m*k := by
    rw [Module.finrank_pi_fintype]
    simp [← Fintype.card_congr pe, Vec]
  rw [he, hd] at hr
  rw [bitRank_eq _ _ hcols, constraint_range b a pe s t hslen htlen hsb hs ht, ← hr]
  exact Nat.add_sub_cancel_left _ _

end Gruppen2048.Binary
