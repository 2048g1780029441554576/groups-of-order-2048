module

public import Gruppen2048.PcFlagExtend
public import Gruppen2048.PcRankCert
public import Gruppen2048.PcSingleCert

/-!
# Abdeckung zweidimensionaler Räume durch Fahnen

Statt alle Ebenen einzeln zu verschieben, wird nur eine ausgezeichnete Gerade
der Ebene entlang geprüfter Wege auf einen Vertreter gebracht. Erst danach
wird diese Gerade wieder zu einer Basis der ganzen Ebene ergänzt. Es genügen
daher Wege für die einzelnen zulässigen Masken.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Jede nichtleere Teilsumme einer Basis darf für sich allein als
ausgezeichnete Gerade verwendet werden. Die Ordnung des Kerns bleibt gleich. -/
theorem HasBasis.toSingle {p : List ℕ} {k : ℕ} {G : Type} [Group G] {rs : Code}
    {bs : List ℕ} {a : ℕ} (h : HasBasis p k G (rs,bs)) (ha : a ∈ (combos bs).tail) :
    HasBasis p k G (rs,[a]) := by
  obtain ⟨H,i,hh,φ,xs,hφ,hk,hp,hl⟩ := h
  refine ⟨H,i,hh,φ,xs,hφ,hk,hp,fun x hx => ?_⟩
  -- Die einzige nichtleere Teilsumme von `[a]` ist `a` selbst.
  have he : x = a := by
    simp [combos] at hx
    omega
  rw [he]
  exact hl a ha

/-- Jede Gruppe mit zweidimensionaler letzter Schicht und Elterncode `rs`
besitzt eine ausgezeichnete Gerade mit zulässiger Maske. -/
theorem exists_flagLine {G : Type} [Group G] [Finite G] {p : List ℕ} {rs : Code}
    {t : Code → ℕ → Bool} {vs : List ℕ} (hv : viable rs t = vs)
    (hg : HasShape G (p ++ [2])) (hpos : 0 < p.length) (hr : Ready p t rs)
    (hq : HasCode (G ⧸ series G p.length) rs) :
    ∃ a ∈ vs, HasBasis p 2 G (rs,[a]) := by
  obtain ⟨bs,hm,hb⟩ :=
    (planeBases_cover vs).candidates hv (fun _ h => plane_good h) hg hpos hr hq
  have hw : GoodBasis 2 vs bs := plane_good hm
  cases bs with
  | nil => exact absurd hw.1 (by simp)
  | cons a l =>
    have ha : a ∈ (combos (a :: l)).tail := basis_mem_tail_combos (by simp)
    exact ⟨a,hw.2 a ha,hb.toSingle ha⟩

/-- Geprüfte Wege zwischen einzelnen Masken führen die ausgezeichnete Gerade
auf einen der Vertreter aus `roots`. -/
theorem exists_flagRoot {G : Type} [Group G] [Finite G] {p : List ℕ} {rs : Code}
    {t : Code → ℕ → Bool} {vs : List ℕ} {as : Mark.LineTable} {z : BasisTree}
    {routes : List PlaneRoute} {roots : List ℕ} (hv : viable rs t = vs)
    (ha : GoodActions rs as) (hc : routesCheck z as routes = true)
    (hs : routes.map Prod.fst = vs.map (fun v => [v]))
    (hz : z.rows = roots.map (fun v => [v]))
    (hg : HasShape G (p ++ [2])) (hpos : 0 < p.length) (hr : Ready p t rs)
    (hq : HasCode (G ⧸ series G p.length) rs) :
    ∃ r ∈ roots, HasBasis p 2 G (rs,[r]) := by
  obtain ⟨a,hav,hb⟩ := exists_flagLine hv hg hpos hr hq
  -- Die einelementige Basis ist Ausgangspunkt eines geprüften Weges.
  have hstart : [a] ∈ routes.map Prod.fst := by
    rw [hs]
    exact List.mem_map.mpr ⟨a,hav,rfl⟩
  obtain ⟨ds,hd,hds⟩ := routesCheck_sound hr.1 ha hc hstart hb
  rw [hz] at hd
  obtain ⟨r,hrr,he⟩ := List.mem_map.mp hd
  have he' : [r] = ds := he
  subst he'
  exact ⟨r,hrr,hds⟩

/-- Fahnenabdeckung: Jede Gruppe mit zweidimensionaler letzter Schicht und
Elterncode `rs` wird durch eine Ebenenbasis beschrieben, deren erster Eintrag
ein Vertreter aus `roots` ist. -/
theorem flagCover {G : Type} [Group G] [Finite G] {p : List ℕ} {rs : Code}
    {t : Code → ℕ → Bool} {vs : List ℕ} {as : Mark.LineTable} {z : BasisTree}
    {routes : List PlaneRoute} {roots : List ℕ} (hv : viable rs t = vs)
    (ha : GoodActions rs as) (hc : routesCheck z as routes = true)
    (hs : routes.map Prod.fst = vs.map (fun v => [v]))
    (hz : z.rows = roots.map (fun v => [v]))
    (hm : ∀ r ∈ roots, r ∈ vs)
    (hg : HasShape G (p ++ [2])) (hpos : 0 < p.length) (hr : Ready p t rs)
    (hq : HasCode (G ⧸ series G p.length) rs) :
    ∃ r ∈ roots, ∃ bs ∈ flagRows vs r, HasBasis p 2 G (rs,bs) := by
  obtain ⟨r,hrr,hb⟩ := exists_flagRoot hv ha hc hs hz hg hpos hr hq
  have hrv : r ∈ viable rs t := by
    rw [hv]
    exact hm r hrr
  -- Die verschobene Gerade wird wieder zu einer Ebene ergänzt.
  obtain ⟨bs,hbs,h⟩ := hb.extendFlag hg hpos hr hrv
  rw [hv] at hbs
  exact ⟨r,hrr,bs,hbs,h⟩

end Gruppen2048.PC
