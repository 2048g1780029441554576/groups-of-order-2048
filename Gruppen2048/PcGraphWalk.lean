module

public import Gruppen2048.PcGraphCross
public import Gruppen2048.PcGraphSame

/-!
# Wege zwischen Graphenfamilien

Ein Zug der markierten Elterngruppe darf die Basis der Masken wechseln: Er
überführt Graphen bezüglich `bs` in Graphen bezüglich `cs`. Ist eine Liste `L`
von Basen unter allen Zügen abgeschlossen und permutieren die zugehörigen
Abbildungen der Parameter eine Familie `A` linearer Abbildungen, so lassen sich
die Werte dieser Familie entlang beliebiger Ketten von Zügen vergleichen.
-/

@[expose] public section

namespace Gruppen2048.PC.Graph

open Gruppen2048.Binary Plane

/-- Ein Zug mit Basiswechsel überführt die Faktoren zu den Masken eines Graphen
bezüglich `bs` in die Faktoren zu den Masken des Bildgraphen bezüglich `cs`. -/
theorem Cross.lines {rs : Code} {bs cs g : List ℕ} {T : Vec 16 →ₗ[F] Vec 16}
    (hs : Cross rs bs cs g T) (hl : bs.length = 8) (hl' : cs.length = 8)
    {G H : Type} [Group G] [Group H] {φ : G →* H} {xs : List H} {q r : Param}
    (hp : Presents rs xs) (he : r.val = T q.val)
    (h : ∀ a ∈ (combos (rowBits bs q.val)).tail, HasLine φ rs xs a) :
    ∀ a ∈ (combos (rowBits cs r.val)).tail,
      HasLine φ rs (Mark.substW xs g) a := by
  intro a ha
  obtain ⟨_, U, B, hB, hU, hstep⟩ := hs
  obtain ⟨w, hw, ew⟩ := (row_mem hl' r.val a).mp ha
  -- Der Koordinatenvektor des Bildgraphen hat ein Urbild unter `B`.
  obtain ⟨v, ev⟩ := hB w
  have hv : v ≠ 0 := by
    intro hz
    apply hw
    rw [← ev, hz, map_zero]
  -- Die Maske zum Urbild gehört zum alten Graphen.
  have hline : HasLine φ rs xs (encode bs (evalG q.val v)) :=
    h _ ((row_mem hl q.val _).mpr ⟨v, hv, rfl⟩)
  have himg : U (evalG q.val v) = evalG r.val w := by
    rw [hU, ev, ← he]
  have hch : LineChange rs xs (Mark.substW xs g)
      (encode bs (evalG q.val v)) (encode cs (U (evalG q.val v))) :=
    (hstep hp).2 (evalG q.val v)
  have hr : HasLine φ rs (Mark.substW xs g)
      (encode cs (U (evalG q.val v))) := hch hline
  rw [himg, ew] at hr
  exact hr

/-- Eine durch einen Graphen bezüglich `bs` beschriebene Gruppe wird nach einem
Zug mit Basiswechsel auch durch einen Graphen bezüglich `cs` beschrieben. -/
theorem Cross.transfer {rs : Code} {bs cs g p : List ℕ}
    {T : Vec 16 →ₗ[F] Vec 16}
    (hs : Cross rs bs cs g T) (hl : bs.length = 8) (hl' : cs.length = 8)
    {G : Type} [Group G] {q : Param}
    (h : HasBasis p 5 G (rs,rowBits bs q.val)) :
    ∃ r : Param, HasBasis p 5 G (rs,rowBits cs r.val) := by
  -- Die homogenisierende Koordinate bleibt fest, das Bild ist ein Parameter.
  have hfix : ∀ x, T x 15 = x 15 := hs.1
  have hq15 : q.val 15 ≠ 0 := q.property
  have hT15 : T q.val 15 ≠ 0 := fun hz => hq15 ((hfix q.val).symm.trans hz)
  obtain ⟨r, er⟩ : ∃ r : Param, r.val = T q.val := ⟨⟨T q.val, hT15⟩, rfl⟩
  obtain ⟨H, hH, hshape, φ, xs, hsurj, hker, hp, hlines⟩ := h
  have hp' : Presents rs xs := hp
  have hlines' : ∀ a ∈ (combos (rowBits bs q.val)).tail,
      HasLine φ rs xs a := hlines
  have hn : ∀ a ∈ (combos (rowBits cs r.val)).tail,
      HasLine φ rs (Mark.substW xs g) a := hs.lines hl hl' hp' er hlines'
  have hpres : Presents rs (Mark.substW xs g) := by
    obtain ⟨_, _, _, _, _, hstep⟩ := hs
    exact (hstep hp').1
  refine ⟨r, ?_⟩
  exact ⟨H, hH, hshape, φ, Mark.substW xs g, hsurj, hker, hpres, hn⟩

/-- Die Liste `L` von Basen ist unter allen Zügen aus `gs` abgeschlossen, und
die zugehörigen Abbildungen der Parameter permutieren die Familie `A`. -/
def Walk {I : Type} (rs : Code) (L : List (List ℕ)) (gs : Mark.Moves)
    (A : I → Vec 16 →ₗ[F] Vec 16) : Prop :=
  ∀ bs ∈ L, ∀ g ∈ gs, ∃ cs ∈ L, ∃ T : Vec 16 →ₗ[F] Vec 16,
    Cross rs bs cs g T ∧ ∃ σ : Equiv.Perm I, ∀ i, (A i).comp T = A (σ i)

/-- Entlang erreichbarer Präsentationen lassen sich eine Basis aus `L` und ein
Parameter mitführen: Die Familie `A` nimmt auf dem neuen Parameter bis auf eine
Permutation dieselben Werte an, und die Teilsummen seiner Zeilen beschreiben
Faktoren bezüglich der neuen Präsentation. -/
theorem Walk.propagate {I : Type} {rs : Code} {bs : List ℕ}
    {L : List (List ℕ)} {gs : Mark.Moves} {A : I → Vec 16 →ₗ[F] Vec 16}
    (hs : Walk rs L gs A) (hlen : ∀ ds ∈ L, List.length ds = 8) (hb : bs ∈ L)
    {G H : Type} [Group G] [Group H] {φ : G →* H} {xs ys : List H} {q : Param}
    (hy : Mark.Reach gs xs ys) (hp : Presents rs xs)
    (hl : ∀ a ∈ (combos (rowBits bs q.val)).tail, HasLine φ rs xs a) :
    ∃ ds ∈ L, ∃ s : Param,
      (∃ σ : Equiv.Perm I, ∀ i, A i s.val = A (σ i) q.val) ∧
        Presents rs ys ∧
          ∀ a ∈ (combos (rowBits ds s.val)).tail, HasLine φ rs ys a := by
  induction hy with
  | refl => exact ⟨bs, hb, q, ⟨Equiv.refl I, fun _ => rfl⟩, hp, hl⟩
  | @step zs g _ hg ih =>
    obtain ⟨ds, hds, s, ⟨σ, hσ⟩, hz, hline⟩ := ih
    obtain ⟨cs, hcs, T, hT, τ, hτ⟩ := hs ds hds g hg
    -- Die homogenisierende Koordinate bleibt fest, das Bild ist ein Parameter.
    have hfix : ∀ x, T x 15 = x 15 := hT.1
    have hs15 : s.val 15 ≠ 0 := s.property
    have hT15 : T s.val 15 ≠ 0 := fun h => hs15 ((hfix s.val).symm.trans h)
    obtain ⟨r, er⟩ : ∃ r : Param, r.val = T s.val := ⟨⟨T s.val, hT15⟩, rfl⟩
    have hpres : Presents rs (Mark.substW zs g) := by
      obtain ⟨_, _, _, _, _, hstep⟩ := hT
      exact (hstep hz).1
    refine ⟨cs, hcs, r, ⟨Equiv.trans τ σ, fun i => ?_⟩, hpres,
      hT.lines (hlen ds hds) (hlen cs hcs) hz er hline⟩
    -- Der neue Zug permutiert die Familie durch `τ`, die bisherige Kette durch `σ`.
    have h1 := DFunLike.congr_fun (hτ i) s.val
    rw [LinearMap.comp_apply] at h1
    rw [er]
    exact h1.trans (hσ (τ i))

/-- Beschreiben zwei Graphen bezüglich der Basen `bs` aus `L` und `cs` dieselbe
Gruppe, so gibt es eine Basis `ds` aus `L` und einen Parameter `s`, dessen
Teilsummen unter denen des zweiten Graphen vorkommen und auf dem die Familie `A`
bis auf eine Permutation der Indizes dieselben Werte wie auf `q` annimmt. -/
theorem Walk.compare {I : Type} {rs : Code} {bs cs p : List ℕ}
    {L : List (List ℕ)} {gs : Mark.Moves}
    {A : I → Vec 16 →ₗ[F] Vec 16} {t : Code → ℕ → Bool}
    (hs : Walk rs L gs A) (hl : ∀ ds ∈ L, List.length ds = 8)
    (hd : ∀ ds ∈ L, ∀ x : Param, GoodBasis 5 (viable rs t) (rowBits ds x.val))
    (hb : bs ∈ L) (hm : Mark.Marked p rs gs) (hr : Ready p t rs)
    (hpos : 0 < p.length)
    {G : Type} [Group G] [Finite G] {q r : Param} (hg : HasShape G (p ++ [5]))
    (hq : HasBasis p 5 G (rs,rowBits bs q.val))
    (hr' : HasBasis p 5 G (rs,rowBits cs r.val))
    (hgood : GoodBasis 5 (viable rs t) (rowBits cs r.val)) :
    ∃ ds ∈ L, ∃ s : Param,
      (∀ a ∈ (combos (rowBits ds s.val)).tail,
        a ∈ (combos (rowBits cs r.val)).tail) ∧
      ∃ σ : Equiv.Perm I, ∀ i, A i q.val = A (σ i) s.val := by
  obtain ⟨H, _, hh, xs, hp⟩ := hm.sound
  have hgq : GoodBasis 5 (viable rs t) (rowBits bs q.val) := hd bs hb q
  -- Beide Graphen liefern eine Projektion auf dieselbe markierte Elterngruppe.
  obtain ⟨φ, hφ, hkφ, hfq⟩ := hq.factors hp hh hpos hr hg hgq
  obtain ⟨χ, hχ, hkχ, hfr⟩ := hr'.factors hp hh hpos hr hg hgood
  -- Die Projektionen unterscheiden sich nur um einen Wechsel der Präsentation.
  obtain ⟨ys, hy, he⟩ :=
    (hg.layer_unmarked_iff hg hh hpos χ hχ hkχ φ hφ hkφ hp hr).mp
      ⟨MulEquiv.refl G⟩
  have hstart : ∀ a ∈ (combos (rowBits bs q.val)).tail, HasLine φ rs xs a := by
    intro a ha
    have hv := hgq.admissible ha
    exact (hfq a hv.1 hv.2).mpr ha
  -- Basis und Parameter werden entlang der Züge mitgeführt.
  obtain ⟨ds, hds, s, ⟨σ, hσ⟩, _, hline⟩ :=
    hs.propagate hl hb (hm.full hp hy) hp hstart
  refine ⟨ds, hds, s, ?_, σ.symm, fun i => ?_⟩
  · -- Alle Teilsummen der Zeilen von `s` sind Teilsummen der Zeilen von `r`.
    intro a ha
    have hv := (hd ds hds s).admissible ha
    exact (hfr a hv.1 hv.2).mp ((he a hv.1 hv.2).mpr (hline a ha))
  · -- Die inverse Permutation liefert die behauptete Richtung.
    have h1 := hσ (σ.symm i)
    rw [Equiv.apply_symm_apply] at h1
    exact h1.symm

end Gruppen2048.PC.Graph
