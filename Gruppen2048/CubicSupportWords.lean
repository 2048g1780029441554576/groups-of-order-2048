module

public import Gruppen2048.CubicProductWord
public import Gruppen2048.CubicLineMap

/-! Die Trägerwörter einer Linearform l kodieren genau die Zeilenformen
auf den Koordinatenformen. Ihr Aufspann ist daher der volle Träger,
also der Aufspann aller Zeilenformen zu l. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

variable {d m : ℕ}

/-- Die von den Trägerwörtern kodierten Vektoren sind genau die
Zeilenformen auf den Koordinatenformen. -/
theorem supportWords_vectors {ps : Places} (h : GoodPlaces d m ps) (l : Covec d) :
    vectors (coeffCodec h) (supportWords d ps (covecCode l)) =
      Set.range (fun i : Fin d => lineForm l (coordForm i)) := by
  apply Set.ext
  intro v
  constructor
  · intro hv
    obtain ⟨x, hx, hxv⟩ :
        ∃ x ∈ (List.range d).map (fun i => lineWord ps (covecCode l) (2^i)),
          coeffCodec h v = unpack m x := hv
    obtain ⟨i, hi, hix⟩ := List.mem_map.mp hx
    have hid : i < d := List.mem_range.mp hi
    -- Die Zweierpotenz ist die Kennzahl der Koordinatenform.
    have hc : x = lineWord ps (covecCode l)
        (covecCode (coordForm (⟨i, hid⟩ : Fin d))) := by
      rw [covec_coord (⟨i, hid⟩ : Fin d)]
      exact hix.symm
    rw [hc, lineWord_eq h l (coordForm (⟨i, hid⟩ : Fin d))] at hxv
    exact Set.mem_range.mpr ⟨⟨i, hid⟩, ((coeffCodec h).injective hxv).symm⟩
  · intro hv
    obtain ⟨i, hi⟩ := Set.mem_range.mp hv
    have hvi : v = lineForm l (coordForm i) := hi.symm
    have hw := lineWord_eq h l (coordForm i)
    rw [covec_coord i] at hw
    change ∃ x ∈ (List.range d).map (fun i => lineWord ps (covecCode l) (2^i)),
      coeffCodec h v = unpack m x
    refine ⟨lineWord ps (covecCode l) (2^i.val),
      List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩, ?_⟩
    rw [hvi]
    exact hw.symm

/-- Die Trägerwörter spannen denselben Unterraum auf wie alle
Zeilenformen zu l. -/
theorem supportWords_span {ps : Places} (h : GoodPlaces d m ps) (l : Covec d) :
    Submodule.span F (vectors (coeffCodec h) (supportWords d ps (covecCode l))) =
      Submodule.span F (Set.range (lineForm l)) := by
  rw [supportWords_vectors h l]
  exact (lineLinear_units l).symm

/-- Jedes Trägerwort hat höchstens m Bits. -/
theorem supportWords_bound {ps : Places} (h : GoodPlaces d m ps) (l : ℕ) :
    ∀ a ∈ supportWords d ps l, a < 2^m := by
  intro a ha
  have ha' : a ∈ (List.range d).map (fun i => lineWord ps l (2^i)) := ha
  obtain ⟨i, _, hi⟩ := List.mem_map.mp ha'
  rw [← hi]
  exact lineWord_bound h l (2^i)

/-- Ein einzelnes Zeilenwort kodiert genau die zugehörige Zeilenform. -/
theorem lineWord_singleton {ps : Places} (h : GoodPlaces d m ps) (l b : Covec d) :
    vectors (coeffCodec h) [lineWord ps (covecCode l) (covecCode b)] =
      {lineForm l b} := by
  apply Set.ext
  intro v
  constructor
  · intro hv
    obtain ⟨x, hx, hxv⟩ :
        ∃ x ∈ [lineWord ps (covecCode l) (covecCode b)],
          coeffCodec h v = unpack m x := hv
    have hc : x = lineWord ps (covecCode l) (covecCode b) :=
      List.mem_singleton.mp hx
    rw [hc, lineWord_eq h l b] at hxv
    exact Set.mem_singleton_iff.mpr ((coeffCodec h).injective hxv)
  · intro hv
    have hvb : v = lineForm l b := Set.mem_singleton_iff.mp hv
    change ∃ x ∈ [lineWord ps (covecCode l) (covecCode b)],
      coeffCodec h v = unpack m x
    refine ⟨lineWord ps (covecCode l) (covecCode b),
      List.mem_singleton.mpr rfl, ?_⟩
    rw [hvb]
    exact (lineWord_eq h l b).symm

end Gruppen2048.Binary.Third.Pairing
