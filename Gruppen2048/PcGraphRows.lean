module

public import Gruppen2048.PcGraphCover
public import Gruppen2048.PcGraphTail
public import Gruppen2048.PcBasisCandidate
public import Mathlib.Data.Fintype.Pi

/-!
# Graphen als Kandidatenliste

Die Zeilen eines homogenisierten Graphen bilden eine gute Basis, und der
Parameter ist durch die nichtleeren Teilsummen seiner Zeilen eindeutig
bestimmt. Da es nur endlich viele Parameter gibt, bilden die Zeilen aller
Graphen eine abdeckende Liste guter Basen. Jede Gruppe der passenden Gestalt
wird daher durch einen Graphen beschrieben.
-/

@[expose] public section

namespace Gruppen2048.PC.Graph

open Gruppen2048.Binary Plane

variable {bs vs : List ℕ}

/-! ### Zeilen als gute Basen -/

/-- Die Zeilen eines Graphen bilden eine gute Basis. -/
theorem GraphData.good (h : GraphData bs vs) (x : Param) :
    GoodBasis 5 vs (rowBits bs x.val) := by
  refine ⟨by simp [rowBits], ?_⟩
  intro a ha
  obtain ⟨v, hv, hva⟩ := (row_mem h.len x.val a).mp ha
  -- Der hohe Anteil eines Graphenpunktes ist das Argument selbst.
  have hh : high (evalG x.val v) ≠ 0 := by
    rw [high_eval]
    exact hv
  exact (h.mem a).mpr ⟨evalG x.val v, hh, hva⟩

/-- Liegen alle nichtleeren Teilsummen der Zeilen eines Graphen unter denen
eines zweiten Graphen, so stimmen die beiden Parameter überein. -/
theorem GraphData.eq_of_subset (h : GraphData bs vs) {x y : Param}
    (hsub : ∀ a ∈ (combos (rowBits bs x.val)).tail,
      a ∈ (combos (rowBits bs y.val)).tail) : x = y := by
  apply param_ext
  intro j
  have hx : encode bs (evalG x.val (unit j)) ∈ (combos (rowBits bs x.val)).tail :=
    (row_mem h.len x.val _).mpr ⟨unit j, cover_unit_ne_zero j, rfl⟩
  obtain ⟨w, _, hw⟩ := (row_mem h.len y.val _).mp (hsub _ hx)
  have he : evalG y.val w = evalG x.val (unit j) := h.inj hw
  -- Der Vergleich der hohen Anteile bestimmt das Argument.
  have hu : w = unit j :=
    (high_eval y w).symm.trans ((congrArg high he).trans (high_eval x (unit j)))
  rw [hu] at he
  exact (evalG_unit x.val j).symm.trans (he.symm.trans (evalG_unit y.val j))

/-! ### Abdeckung durch alle Graphen -/

/-- Es gibt eine Liste, die alle Parameter enthält. -/
theorem exists_param_list : ∃ l : List Param, ∀ x : Param, x ∈ l := by
  haveI hvec : Finite (Vec 16) := inferInstanceAs (Finite (Fin 16 → ZMod 2))
  haveI hpar : Finite Param :=
    Finite.of_injective (fun x : Param => (x.val : Vec 16))
      (fun _ _ e => Subtype.ext e)
  obtain ⟨hf⟩ := nonempty_fintype Param
  exact ⟨(Finset.univ : Finset Param).toList,
    fun x => Finset.mem_toList.mpr (Finset.mem_univ x)⟩

/-- Enthält eine Liste alle Parameter, so bilden die Zeilen der zugehörigen
Graphen eine abdeckende Liste. -/
theorem GraphData.basisCover (h : GraphData bs vs) {l : List Param}
    (hl : ∀ x : Param, x ∈ l) :
    BasisCover 5 vs (l.map (fun x => rowBits bs x.val)) := by
  intro b hz hv
  obtain ⟨x, hx⟩ := h.rows b hz hv
  exact ⟨rowBits bs x.val, List.mem_map.mpr ⟨x, hl x, rfl⟩, hx⟩

/-- Jede Gruppe der passenden Gestalt, deren Elternquotient den Code `rs`
besitzt, wird durch die Zeilen eines Graphen beschrieben. -/
theorem GraphData.candidates {p : List ℕ} {t : Code → ℕ → Bool} {rs : Code}
    (h : GraphData bs (viable rs t)) {G : Type} [Group G] [Finite G]
    (hg : HasShape G (p ++ [5])) (hpos : 0 < p.length) (hr : Ready p t rs)
    (hc : HasCode (G ⧸ series G p.length) rs) :
    ∃ x : Param, HasBasis p 5 G (rs,rowBits bs x.val) := by
  obtain ⟨l, hl⟩ := exists_param_list
  have hcov : BasisCover 5 (viable rs t) (l.map (fun x => rowBits bs x.val)) :=
    h.basisCover hl
  have hgood : ∀ ys ∈ l.map (fun x : Param => rowBits bs x.val),
      GoodBasis 5 (viable rs t) ys := by
    intro ys hys
    obtain ⟨x, _, hx⟩ := List.mem_map.mp hys
    subst hx
    exact h.good x
  obtain ⟨ys, hys, hb⟩ :=
    BasisCover.candidates (p := p) (t := t) (rs := rs) hcov rfl hgood hg hpos hr hc
  -- Die gefundene Basis stammt von einem Parameter der Liste.
  obtain ⟨x, _, hx⟩ := List.mem_map.mp hys
  subst hx
  exact ⟨x, hb⟩

end Gruppen2048.PC.Graph
