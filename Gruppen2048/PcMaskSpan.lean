module

public import Gruppen2048.PcMaskEncode
public import Gruppen2048.PcKernel

/-!
# XOR-Kombinationen als Bild der Kodierung

Die Liste `combos bs` enthält genau die Werte der Spaltenabbildung
`applyBits bs`, also genau die Bilder der Koordinatenvektoren unter `encode bs`.
Haben die Spalten vollen Rang, so ist `encode bs` injektiv.
-/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

/-! ## Kombinationen und Spaltenabbildung -/

/-- Bei gerader Maske wird die erste Spalte nicht verwendet. -/
theorem applyBits_cons_double (c : ℕ) (cs : List ℕ) (n : ℕ) :
    applyBits (c :: cs) (2 * n) = applyBits cs n := by
  have h0 : (2 * n).testBit 0 = false := by
    rw [Nat.testBit_zero]
    exact decide_eq_false (by omega)
  have h1 : (2 * n) >>> 1 = n := by
    rw [Nat.shiftRight_eq_div_pow]
    omega
  rw [applyBits, h0, h1] ; simp

/-- Bei ungerader Maske wird die erste Spalte addiert. -/
theorem applyBits_cons_double_add_one (c : ℕ) (cs : List ℕ) (n : ℕ) :
    applyBits (c :: cs) (2 * n + 1) = c ^^^ applyBits cs n := by
  have h0 : (2 * n + 1).testBit 0 = true := by
    rw [Nat.testBit_zero]
    exact decide_eq_true (by omega)
  have h1 : (2 * n + 1) >>> 1 = n := by
    rw [Nat.shiftRight_eq_div_pow]
    omega
  rw [applyBits, h0, h1] ; simp

/-- Die XOR-Kombinationen sind genau die Werte von `applyBits`. -/
theorem mem_combos_iff_apply (bs : List ℕ) (a : ℕ) :
    a ∈ combos bs ↔ ∃ n : ℕ, applyBits bs n = a := by
  induction bs generalizing a with
  | nil =>
    constructor
    · intro h
      have h0 : a = 0 := by simpa [combos] using h
      exact ⟨0, h0.symm⟩
    · rintro ⟨n, rfl⟩
      simp [combos, applyBits]
  | cons c cs ih =>
    have hs : combos (c :: cs) = combos cs ++ (combos cs).map (fun x => c ^^^ x) := rfl
    rw [hs, List.mem_append, List.mem_map]
    constructor
    · rintro (h | ⟨x, hx, rfl⟩)
      · obtain ⟨n, hn⟩ := (ih a).mp h
        exact ⟨2 * n, (applyBits_cons_double c cs n).trans hn⟩
      · obtain ⟨n, hn⟩ := (ih x).mp hx
        exact ⟨2 * n + 1, by rw [applyBits_cons_double_add_one, hn]⟩
    · rintro ⟨n, rfl⟩
      -- Zerlegung der Maske in unterstes Bit und Rest
      obtain ⟨k, hk⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
      rcases hk with rfl | rfl
      · left
        rw [applyBits_cons_double]
        exact (ih _).mpr ⟨k, rfl⟩
      · right
        exact ⟨applyBits cs k, (ih _).mpr ⟨k, rfl⟩,
          (applyBits_cons_double_add_one c cs k).symm⟩

/-- Die XOR-Kombinationen sind genau die kodierten Koordinatenvektoren. -/
theorem mem_combos_iff_encode {d : ℕ} {bs : List ℕ} (hl : bs.length = d) (a : ℕ) :
    a ∈ combos bs ↔ ∃ v : Vec d, encode bs v = a := by
  rw [mem_combos_iff_apply]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨unpack d n, encode_apply hl n⟩
  · rintro ⟨v, rfl⟩
    exact ⟨coords v, rfl⟩

/-! ## Rechteckige Bitmatrizen -/

/-- Die lineare Abbildung zu einer Liste von `d` Spalten der Höhe `m`. -/
def rectMap (d m : ℕ) (bs : List ℕ) : Vec d →ₗ[F] Vec m where
  toFun x := ∑ i : Fin d, x i • unpack m (bs[i.val]!)
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [mul_smul, Finset.smul_sum]

/-- Einheitsvektoren werden auf die Spalten abgebildet. -/
theorem rectMap_unit {d m : ℕ} {bs : List ℕ} (i : Fin d) :
    rectMap d m bs (unit i) = unpack m (bs[i.val]!) := by
  simp [rectMap, unit]

/-- Nach dem Entpacken ist die Kodierung die lineare Abbildung `rectMap`. -/
theorem unpack_encode_eq_rectMap {d m : ℕ} {bs : List ℕ} (hl : bs.length = d) (x : Vec d) :
    unpack m (encode bs x) = rectMap d m bs x :=
  unpack_encode hl x

/-- Der Spaltenraum ist das Bild jeder linearen Abbildung, die die
Einheitsvektoren auf die Spalten abbildet. -/
theorem span_columns_eq_range {d m : ℕ} {bs : List ℕ} {f : Vec d →ₗ[F] Vec m}
    (hl : bs.length = d) (hu : ∀ i : Fin d, f (unit i) = unpack m (bs[i.val]!)) :
    Submodule.span F {v | v ∈ bs.map (unpack m)} = LinearMap.range f := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
    refine ⟨unit ⟨i, hl ▸ hi⟩, ?_⟩
    rw [hu]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  · rintro _ ⟨x, rfl⟩
    rw [← vec_units x, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul, hu]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    apply List.mem_map.mpr
    have hi : i.val < bs.length := hl.symm ▸ i.isLt
    exact ⟨_, List.getElem_mem hi, by simp [List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem hi]⟩

/-- Der berechnete Bitrang ist die Dimension des Bildes von `rectMap`. -/
theorem finrank_range_rectMap {d m : ℕ} {bs : List ℕ} (hl : bs.length = d)
    (hb : ∀ a ∈ bs, a < 2 ^ m) :
    Module.finrank F (LinearMap.range (rectMap d m bs)) = bitRank bs := by
  rw [← span_columns_eq_range (f := rectMap d m bs) hl rectMap_unit]
  exact (bitRank_eq m bs hb).symm

/-- Bei vollem Spaltenrang ist `rectMap` injektiv. -/
theorem rectMap_injective {d m : ℕ} {bs : List ℕ} (hl : bs.length = d)
    (hb : ∀ a ∈ bs, a < 2 ^ m) (hr : bitRank bs = d) :
    Function.Injective (rectMap d m bs) := by
  have himg : Module.finrank F (LinearMap.range (rectMap d m bs)) = d :=
    (finrank_range_rectMap hl hb).trans hr
  have hdim : Module.finrank F (Vec d) = d := by
    rw [Module.finrank_pi, Fintype.card_fin]
  have hsum := LinearMap.finrank_range_add_finrank_ker (rectMap d m bs)
  -- Nach dem Rangsatz ist der Kern nulldimensional.
  have hzero : Module.finrank F (LinearMap.ker (rectMap d m bs)) = 0 := by
    omega
  have hker : LinearMap.ker (rectMap d m bs) = ⊥ := Submodule.finrank_eq_zero.mp hzero
  exact LinearMap.ker_eq_bot.mp hker

/-! ## Injektivität der Kodierung -/

/-- Bei vollem Spaltenrang ist die Kodierung injektiv. -/
theorem encode_injective {d m : ℕ} {bs : List ℕ} (hl : bs.length = d)
    (hb : ∀ a ∈ bs, a < 2 ^ m) (hr : bitRank bs = d) :
    Function.Injective (encode (d := d) bs) := by
  intro x y hxy
  apply rectMap_injective hl hb hr
  have h : unpack m (encode bs x) = unpack m (encode bs y) := congrArg (unpack m) hxy
  exact (unpack_encode_eq_rectMap hl x).symm.trans
    (h.trans (unpack_encode_eq_rectMap hl y))

end Gruppen2048.PC.Plane
