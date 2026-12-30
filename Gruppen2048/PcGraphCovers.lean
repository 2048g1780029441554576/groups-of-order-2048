module

public import Gruppen2048.PcGraphRows
public import Gruppen2048.PcHyperplane

/-!
# Abdeckung durch mehrere Graphenkarten

Ein einzelner Graph beschreibt nur die fünfdimensionalen Maskenräume einer
passenden Zeilenmenge. Hier wird die Abdeckung durch eine beliebige endliche
Vereinigung solcher Karten behandelt. Das Hyperebenenargument erlaubt es, für
jede nichttriviale Zeile eine eigene Karte zu wählen. Aus einer Abdeckung
entsteht wieder eine Kandidatenliste für die Gruppen der passenden Gestalt.
-/

@[expose] public section

namespace Gruppen2048.PC.Graph

open Gruppen2048.Binary Plane

/-! ### Begriff der Abdeckung -/

/-- Jeder fünfdimensionale Maskenraum innerhalb von `vs` enthält die Zeilen
eines Graphen, dessen Karte zur Liste `L` gehört. -/
def Covered (vs : List ℕ) (L : List (List ℕ)) : Prop :=
  ∀ b : Fin 5 → ℕ, 0 ∉ maskLines b → (∀ a ∈ maskLines b, a ∈ vs) →
    ∃ bs ∈ L, ∃ x : Param, ∀ a ∈ rowBits bs x.val, a ∈ maskLines b

/-- Eine Abdeckung bleibt beim Vergrößern der Kartenliste und beim
Verkleinern der Zeilenmenge erhalten. -/
theorem Covered.mono {vs ws : List ℕ} {L M : List (List ℕ)} (h : Covered vs L)
    (hw : ∀ a ∈ ws, a ∈ vs) (hL : ∀ bs ∈ L, bs ∈ M) : Covered ws M := by
  intro b hz hb
  obtain ⟨bs, hbs, x, hx⟩ := h b hz (fun a ha => hw a (hb a ha))
  exact ⟨bs, hL bs hbs, x, hx⟩

/-- Eine einzelne Graphenkarte deckt ihre Zeilenmenge ab. -/
theorem covered_single {bs vs : List ℕ} (h : GraphData bs vs) :
    Covered vs [bs] := by
  intro b hz hv
  obtain ⟨x, hx⟩ := h.rows b hz hv
  exact ⟨bs, List.mem_singleton.mpr rfl, x, hx⟩

/-! ### Rückführung auf Hyperebenen -/

/-- Besitzt jede Hyperebene, die durch eine nichttriviale Zeile aus `ws`
gegeben ist, eine Graphenkarte aus `L`, so deckt `L` die ganze Zeilenmenge
ab. -/
theorem covered_hyper {L : List (List ℕ)} {ws vs : List ℕ}
    (h : ∀ i j : Fin 64, i ≠ j → ws.contains (ws[i.val]! ^^^ ws[j.val]!) = true ∧
      (ws[i.val]! ^^^ ws[j.val]!) ≠ 0)
    (hc : ∀ r ∈ ws, r ≠ 0 →
      ∃ bs ∈ L, GraphData bs (vs.filter fun x => !(parity (r &&& x)))) :
    Covered vs L := by
  intro b hz hb
  -- Der Maskenraum liegt in einer Hyperebene.
  obtain ⟨r, hr, hr0, hp⟩ := maskLines_hyperplane h b
  obtain ⟨bs, hbs, hg⟩ := hc r hr hr0
  have hf : ∀ a ∈ maskLines b, a ∈ vs.filter fun x => !(parity (r &&& x)) := by
    intro a ha
    refine List.mem_filter.2 ⟨hb a ha, ?_⟩
    simp [hp a ha]
  -- Die Karte dieser Hyperebene liefert den gesuchten Graphen.
  obtain ⟨x, hx⟩ := hg.rows b hz hf
  exact ⟨bs, hbs, x, hx⟩

/-! ### Kandidatenlisten -/

/-- Enthält `l` alle Parameter, so bilden die Zeilen aller Graphen zu den
Karten aus `L` eine abdeckende Liste. -/
theorem Covered.basisCover {vs : List ℕ} {L : List (List ℕ)} (h : Covered vs L)
    {l : List Param} (hl : ∀ x : Param, x ∈ l) :
    BasisCover 5 vs
      (L.flatMap (fun bs => l.map (fun x : Param => rowBits bs x.val))) := by
  intro b hz hv
  obtain ⟨bs, hbs, x, hx⟩ := h b hz hv
  exact ⟨rowBits bs x.val,
    List.mem_flatMap.mpr ⟨bs, hbs, List.mem_map.mpr ⟨x, hl x, rfl⟩⟩, hx⟩

/-- Jede Gruppe der passenden Gestalt, deren Elternquotient den Code `rs`
besitzt, wird durch die Zeilen eines Graphen zu einer Karte aus `L`
beschrieben. -/
theorem Covered.candidates {L : List (List ℕ)} {p : List ℕ}
    {t : Code → ℕ → Bool} {rs : Code}
    (h : Covered (viable rs t) L)
    (hv : ∀ bs ∈ L, ∀ q : Param, GoodBasis 5 (viable rs t) (rowBits bs q.val))
    {G : Type} [Group G] [Finite G] (hg : HasShape G (p ++ [5]))
    (hpos : 0 < p.length) (hr : Ready p t rs)
    (hc : HasCode (G ⧸ series G p.length) rs) :
    ∃ bs ∈ L, ∃ q : Param, HasBasis p 5 G (rs,rowBits bs q.val) := by
  obtain ⟨l, hl⟩ := exists_param_list
  have hcov : BasisCover 5 (viable rs t)
      (L.flatMap (fun bs => l.map (fun x : Param => rowBits bs x.val))) :=
    h.basisCover hl
  have hgood : ∀ ys ∈ L.flatMap (fun bs => l.map (fun x : Param => rowBits bs x.val)),
      GoodBasis 5 (viable rs t) ys := by
    intro ys hys
    obtain ⟨bs, hbs, hm⟩ := List.mem_flatMap.mp hys
    obtain ⟨q, _, hq⟩ := List.mem_map.mp hm
    subst hq
    exact hv bs hbs q
  obtain ⟨ys, hys, hb⟩ :=
    BasisCover.candidates (p := p) (t := t) (rs := rs) hcov rfl hgood hg hpos hr hc
  -- Die gefundene Basis stammt von einer Karte und einem Parameter.
  obtain ⟨bs, hbs, hm⟩ := List.mem_flatMap.mp hys
  obtain ⟨q, _, hq⟩ := List.mem_map.mp hm
  subst hq
  exact ⟨bs, hbs, q, hb⟩

end Gruppen2048.PC.Graph
