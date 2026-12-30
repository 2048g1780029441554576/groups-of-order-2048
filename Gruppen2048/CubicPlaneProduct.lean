module

public import Gruppen2048.CubicCoeffWords
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Die Produktebene einer Linearform

Für eine feste Linearform `l` ist `b ↦ productCol l b` linear. Die Bilder der
Koordinatenformen erzeugen daher den Raum aller Produkte `l * b`. Die Wörter
`pureWords` kodieren genau diese Bilder, ihr Aufspann ist also der Raum aller
Produkte mit dem Faktor `l`.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

variable {d m : ℕ}

/-! ### Linearität des Produkts im zweiten Faktor -/

/-- Ein Skalar ist null oder eins. -/
theorem pureScalar_cases (c : F) : c = 0 ∨ c = 1 := by
  first
    | exact scalar_cases c
    | (revert c; decide)

/-- Das Produkt mit der Nullform verschwindet. -/
theorem pureCol_zero (l : Covec d) :
    productCol l (0 : Covec d) = (0 : Pair d → Vec 1) := by
  have h := productCol_add_right l 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero (productCol l 0)).symm)

/-- Das Produkt ist im zweiten Faktor homogen. -/
theorem pureCol_smul (l : Covec d) (c : F) (b : Covec d) :
    productCol l (c • b) = c • productCol l b := by
  rcases pureScalar_cases c with hc | hc
  · rw [hc, zero_smul, zero_smul, pureCol_zero]
  · rw [hc, one_smul, one_smul]

/-- Das Produkt mit festem erstem Faktor `l` als lineare Abbildung. -/
def pureLinear (l : Covec d) : Covec d →ₗ[F] (Pair d → Vec 1) where
  toFun := productCol l
  map_add' b c := productCol_add_right l b c
  map_smul' c b := pureCol_smul l c b

theorem pureLinear_apply (l b : Covec d) :
    pureLinear l b = productCol l b := rfl

/-- Die Produkte mit `l` erzeugen genau das Bild der linearen Abbildung. -/
theorem pureLinear_range (l : Covec d) :
    Submodule.span F (Set.range (productCol l)) =
      LinearMap.range (pureLinear l) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun b => ?_)
    exact LinearMap.mem_range_self (pureLinear l) b
  · intro y hy
    obtain ⟨b, hb⟩ := LinearMap.mem_range.mp hy
    rw [← hb]
    exact Submodule.subset_span (Set.mem_range_self (f := productCol l) b)

/-! ### Erzeugung durch die Koordinatenformen -/

/-- Entwicklung einer Linearform nach den Koordinatenformen. -/
theorem pureCovec_sum (b : Covec d) :
    b = ∑ i : Fin d,
      b (fun j : Fin d => if i = j then (1 : F) else 0) • coordForm i := by
  refine LinearMap.ext fun x => ?_
  have hs : (∑ i : Fin d,
      b (fun j : Fin d => if i = j then (1 : F) else 0) • coordForm i :
        Covec d) x =
      ∑ i : Fin d,
        (b (fun j : Fin d => if i = j then (1 : F) else 0) • coordForm i :
          Covec d) x :=
    LinearMap.sum_apply _ _ _
  refine Eq.trans ?_ hs.symm
  refine (LinearMap.pi_apply_eq_sum_univ b x).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  change x i * b (fun j : Fin d => if i = j then (1 : F) else 0) =
    b (fun j : Fin d => if i = j then (1 : F) else 0) * x i
  exact mul_comm _ _

/-- Entwicklung des Produkts nach den Koordinatenformen. -/
theorem pureCol_expand (l b : Covec d) :
    productCol l b = ∑ i : Fin d,
      b (fun j : Fin d => if i = j then (1 : F) else 0) •
        productCol l (coordForm i) := by
  calc
    productCol l b = pureLinear l b := rfl
    _ = pureLinear l (∑ i : Fin d,
        b (fun j : Fin d => if i = j then (1 : F) else 0) • coordForm i) :=
      congrArg (pureLinear l) (pureCovec_sum b)
    _ = ∑ i : Fin d,
        b (fun j : Fin d => if i = j then (1 : F) else 0) •
          productCol l (coordForm i) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ =>
        (pureLinear l).map_smul
          (b (fun j : Fin d => if i = j then (1 : F) else 0)) (coordForm i)

/-- Die Produkte von `l` mit den Koordinatenformen erzeugen bereits alle
Produkte mit dem Faktor `l`. -/
theorem pureLinear_units (l : Covec d) :
    Submodule.span F (Set.range (productCol l)) =
      Submodule.span F
        (Set.range (fun i : Fin d => productCol l (coordForm i))) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun b => ?_)
    change productCol l b ∈
      Submodule.span F
        (Set.range (fun i : Fin d => productCol l (coordForm i)))
    rw [pureCol_expand l b]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span
      (Set.mem_range_self
        (f := fun i : Fin d => productCol l (coordForm i)) i)
  · refine Submodule.span_mono (Set.range_subset_iff.mpr fun i => ?_)
    exact Set.mem_range_self (f := productCol l) (coordForm i)

/-! ### Die kodierenden Wörter -/

/-- Die Produktwörter der Kennzahl `l` mit allen Koordinatenformen. -/
def pureWords (d : ℕ) (ps : Places) (l : ℕ) : List ℕ :=
  (List.range d).map (fun i => productWord ps l (2^i))

/-- Es gibt genau ein Produktwort je Koordinatenform. -/
theorem pureWords_length (d : ℕ) (ps : Places) (l : ℕ) :
    (pureWords d ps l).length = d := by
  rw [pureWords, List.length_map, List.length_range]

/-- Die von den Produktwörtern kodierten Vektoren sind genau die Produkte
von `l` mit den Koordinatenformen. -/
theorem pureWords_vectors {ps : Places} (h : GoodPlaces d m ps) (l : Covec d) :
    vectors (coeffCodec h) (pureWords d ps (covecCode l)) =
      Set.range (fun i : Fin d => productCol l (coordForm i)) := by
  apply Set.ext
  intro v
  constructor
  · intro hv
    obtain ⟨x, hx, hxv⟩ :
        ∃ x ∈ (List.range d).map
            (fun i => productWord ps (covecCode l) (2^i)),
          coeffCodec h v = unpack m x := hv
    obtain ⟨i, hi, hix⟩ := List.mem_map.mp hx
    have hid : i < d := List.mem_range.mp hi
    -- Die Zweierpotenz ist die Kennzahl der Koordinatenform.
    have hc : x = productWord ps (covecCode l)
        (covecCode (coordForm (⟨i, hid⟩ : Fin d))) := by
      rw [covec_coord (⟨i, hid⟩ : Fin d)]
      exact hix.symm
    rw [hc, productWord_eq h l (coordForm (⟨i, hid⟩ : Fin d))] at hxv
    exact Set.mem_range.mpr
      ⟨⟨i, hid⟩, ((coeffCodec h).injective hxv).symm⟩
  · intro hv
    obtain ⟨i, hi⟩ := Set.mem_range.mp hv
    have hvi : v = productCol l (coordForm i) := hi.symm
    have hw := productWord_eq h l (coordForm i)
    rw [covec_coord i] at hw
    change ∃ x ∈ (List.range d).map
        (fun i => productWord ps (covecCode l) (2^i)),
      coeffCodec h v = unpack m x
    refine ⟨productWord ps (covecCode l) (2^i.val),
      List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩, ?_⟩
    rw [hvi]
    exact hw.symm

/-- Die Produktwörter spannen denselben Unterraum auf wie alle Produkte
mit dem Faktor `l`. -/
theorem pureWords_span {ps : Places} (h : GoodPlaces d m ps) (l : Covec d) :
    Submodule.span F (vectors (coeffCodec h) (pureWords d ps (covecCode l))) =
      Submodule.span F (Set.range (productCol l)) := by
  rw [pureWords_vectors h l]
  exact (pureLinear_units l).symm

end Gruppen2048.Binary.Third.Pairing
