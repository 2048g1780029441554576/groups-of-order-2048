module

public import Gruppen2048.CubicLineBits
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Abel

/-!
# Die Linienform als lineare Abbildung

Für eine feste Linearform `l` ist `b ↦ lineForm l b` über dem Körper mit zwei
Elementen linear, obwohl der Summand `productCol b b` quadratisch aussieht.
Der Kern wird von `l` erzeugt. Mit dem Rangsatz folgt die Dimension des
Bildes, und die Bilder der Koordinatenformen erzeugen das ganze Bild.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

/-! ### Rechnen in Charakteristik zwei -/

section CharTwo

variable {V : Type*} [AddCommGroup V] [Module F V]

/-- Jeder Vektor ist zu sich selbst entgegengesetzt. -/
theorem lineMap_double (v : V) : v + v = 0 := by
  have h2 : (1 : F) + 1 = 0 := by decide
  have h : ((1 : F) + 1) • v = v + v := by
    rw [add_smul, one_smul]
  rw [← h, h2, zero_smul]

/-- Der doppelt auftretende gemischte Term `x` hebt sich weg. -/
theorem lineMap_cancel (a x c e f : V) :
    ((a + x) + (x + c)) + (e + f) = (a + e) + (c + f) := by
  have h : ((a + x) + (x + c)) + (e + f) =
      ((a + e) + (c + f)) + (x + x) := by abel
  rw [h, lineMap_double x, add_zero]

end CharTwo

variable {d : ℕ}

/-! ### Linearität im zweiten Argument -/

/-- Die Linienform ist im zweiten Argument additiv. -/
theorem lineMap_add (l b c : Covec d) :
    lineForm l (b + c) = lineForm l b + lineForm l c := by
  change productCol (b + c) (b + c) + productCol l (b + c) =
    (productCol b b + productCol l b) + (productCol c c + productCol l c)
  rw [productCol_add b c (b + c), productCol_add_right b b c,
    productCol_add_right c b c, productCol_add_right l b c,
    productCol_symm c b]
  exact lineMap_cancel _ _ _ _ _

/-- Die Linienform verschwindet auf der Nullform. -/
theorem lineMap_zero (l : Covec d) : lineForm l 0 = 0 := by
  have h := lineMap_add l 0 0
  rw [add_zero] at h
  exact h.trans (lineMap_double _)

/-- Die Linienform ist im zweiten Argument homogen. -/
theorem lineMap_smul (l : Covec d) (c : F) (b : Covec d) :
    lineForm l (c • b) = c • lineForm l b := by
  rcases scalar_cases c with hc | hc
  · rw [hc, zero_smul, zero_smul, lineMap_zero]
  · rw [hc, one_smul, one_smul]

/-- Die Linienform verschwindet auf `l` selbst. -/
theorem lineMap_self (l : Covec d) : lineForm l l = 0 := by
  change productCol l l + productCol l l = 0
  exact lineMap_double _

/-- Die Linienform zu festem `l` als lineare Abbildung. -/
def lineLinear (l : Covec d) : Covec d →ₗ[F] Coeffs d where
  toFun := lineForm l
  map_add' b c := lineMap_add l b c
  map_smul' c b := lineMap_smul l c b

theorem lineLinear_apply (l b : Covec d) : lineLinear l b = lineForm l b := rfl

/-! ### Kern und Fasern -/

/-- Genau die Nullform und `l` werden auf null abgebildet. -/
theorem lineMap_eq_zero (l b : Covec d) :
    lineForm l b = 0 ↔ b = 0 ∨ b = l := by
  constructor
  · intro h
    by_cases hb : b = 0
    · exact Or.inl hb
    · by_cases hl : b = l
      · exact Or.inr hl
      · exact absurd h (lineForm_ne_zero l b hb hl)
  · intro h
    rcases h with hb | hl
    · rw [hb]
      exact lineMap_zero l
    · rw [hl]
      exact lineMap_self l

/-- Der Kern wird von `l` erzeugt. -/
theorem lineLinear_ker (l : Covec d) :
    LinearMap.ker (lineLinear l) = Submodule.span F {l} := by
  apply Submodule.ext
  intro b
  rw [LinearMap.mem_ker, lineLinear_apply, Submodule.mem_span_singleton]
  constructor
  · intro h
    rcases (lineMap_eq_zero l b).mp h with hb | hl
    · exact ⟨0, by rw [hb, zero_smul]⟩
    · exact ⟨1, by rw [hl, one_smul]⟩
  · rintro ⟨c, hc⟩
    rw [← hc, lineMap_smul, lineMap_self, smul_zero]

/-- Zwei Linearformen haben genau dann dasselbe Bild, wenn sie gleich sind oder
sich um `l` unterscheiden. -/
theorem lineLinear_fiber (l a b : Covec d) :
    lineLinear l a = lineLinear l b ↔ a = b ∨ a = l + b := by
  have h : lineLinear l a = lineLinear l b ↔ lineForm l (a - b) = 0 := by
    rw [← lineLinear_apply l (a - b), map_sub, sub_eq_zero]
  rw [h, lineMap_eq_zero, sub_eq_zero, sub_eq_iff_eq_add]

/-! ### Bild und Rang -/

/-- Die Werte der Linienform erzeugen genau das Bild der linearen Abbildung. -/
theorem lineLinear_range (l : Covec d) :
    Submodule.span F (Set.range (lineForm l)) =
      LinearMap.range (lineLinear l) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun b => ?_)
    exact LinearMap.mem_range_self (lineLinear l) b
  · intro y hy
    obtain ⟨b, hb⟩ := LinearMap.mem_range.mp hy
    rw [← hb]
    exact Submodule.subset_span (Set.mem_range_self (f := lineForm l) b)

/-- Der Raum der Linearformen hat die Dimension `d`. -/
theorem lineMap_finrank_covec : Module.finrank F (Covec d) = d := by
  have h1 : Module.finrank F (Covec d) = Module.finrank F (Vec d) :=
    Subspace.dual_finrank_eq
  have h2 : Module.finrank F (Fin d → F) = d := by
    rw [Module.finrank_fin_fun]
  exact h1.trans h2

/-- Der Rang der Linienform: voll für `l = 0`, sonst um eins kleiner. -/
theorem lineLinear_rank (l : Covec d) [Decidable (l = 0)] :
    Module.finrank F (Submodule.span F (Set.range (lineForm l))) =
      if l = 0 then d else d - 1 := by
  have h : Module.finrank F (LinearMap.range (lineLinear l)) +
      Module.finrank F (LinearMap.ker (lineLinear l)) =
        Module.finrank F (Covec d) :=
    LinearMap.finrank_range_add_finrank_ker (lineLinear l)
  rw [lineLinear_ker, ← lineLinear_range, lineMap_finrank_covec] at h
  split_ifs with hl
  · have h0 : Module.finrank F (Submodule.span F {l}) = 0 := by
      rw [hl, Submodule.span_zero_singleton, finrank_bot]
    rw [h0, add_zero] at h
    exact h
  · have h1 : Module.finrank F (Submodule.span F {l}) = 1 :=
      finrank_span_singleton hl
    rw [h1] at h
    exact Nat.eq_sub_of_add_eq h

/-! ### Erzeugung durch die Koordinatenformen -/

/-- Entwicklung der Linienform nach den Koordinatenformen. -/
theorem lineMap_expand (l b : Covec d) :
    lineForm l b = ∑ i : Fin d, b (unit i) • lineForm l (coordForm i) := by
  calc
    lineForm l b = lineLinear l b := rfl
    _ = lineLinear l (∑ i : Fin d, b (unit i) • coordForm i) :=
      congrArg (lineLinear l) (covec_eq_sum b)
    _ = ∑ i : Fin d, b (unit i) • lineForm l (coordForm i) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ =>
        (lineLinear l).map_smul (b (unit i)) (coordForm i)

/-- Die Bilder der Koordinatenformen erzeugen bereits das ganze Bild. -/
theorem lineLinear_units (l : Covec d) :
    Submodule.span F (Set.range (lineForm l)) =
      Submodule.span F (Set.range (fun i => lineForm l (coordForm i))) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun b => ?_)
    change lineForm l b ∈
      Submodule.span F (Set.range (fun i : Fin d => lineForm l (coordForm i)))
    rw [lineMap_expand l b]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span
      (Set.mem_range_self (f := fun i : Fin d => lineForm l (coordForm i)) i)
  · refine Submodule.span_mono (Set.range_subset_iff.mpr fun i => ?_)
    exact Set.mem_range_self (f := lineForm l) (coordForm i)

end Gruppen2048.Binary.Third.Pairing
