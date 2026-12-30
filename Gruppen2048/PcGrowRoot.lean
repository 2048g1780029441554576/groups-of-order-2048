module

public import Gruppen2048.PcGrowFlag
public import Gruppen2048.PcFlagExtend
public import Gruppen2048.PcRankCert
public import Gruppen2048.PcSingleCert

/-!
# Ausgezeichnete Geraden bei beliebigem Rang der letzten Schicht

Die Aussagen über ausgezeichnete Geraden werden von Rang zwei auf jeden
positiven Rang `k` der letzten Schicht übertragen. Eine abdeckende Liste von
Basen wird dafür nicht gebraucht: Der Maskenraum über einer festen Projektion
enthält für `0 < k` bereits seinen ersten Basisvektor, und dieser ist eine
zulässige Maske. Geprüfte Wege verschieben die Gerade danach auf einen
Vertreter.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Die einzige nichtleere Teilsumme einer einelementigen Liste ist ihr Eintrag. -/
theorem growLine_single_eq {x a : ℕ} (hx : x ∈ (combos [a]).tail) : x = a := by
  simp [combos] at hx
  omega

/-- Über jeder festen Projektion auf eine markierte Elterngruppe gibt es bei
positivem Rang der letzten Schicht eine zulässige Maske, die als
eindimensionaler Faktor auftritt. -/
theorem HasShape.exists_growLine_over {G H : Type} [Group G] [Finite G] [Group H]
    {p : List ℕ} {k : ℕ} {rs : Code} {xs : List H} {t : Code → ℕ → Bool}
    (hg : HasShape G (p ++ [k])) (hk : 0 < k) (hh : HasShape H p) (hpos : 0 < p.length)
    (φ : G →* H) (hφ : Function.Surjective φ) (hc : Nat.card φ.ker = 2^k)
    (hp : Presents rs xs) (hr : Ready p t rs) :
    ∃ a ∈ viable rs t, HasLine φ rs xs a := by
  obtain ⟨d,_,hd,_⟩ := hg.exists_line_space hh hpos φ hφ hc hp hr
  -- Wegen `0 < k` gibt es einen ersten Basisvektor des Maskenraums.
  have hm : d ⟨0,hk⟩ ∈ maskLines d := maskLines_basis_mem d ⟨0,hk⟩
  exact ⟨d ⟨0,hk⟩,(hd _ hm).1,(hd _ hm).2⟩

/-- Jede Gruppe mit letzter Schicht von positivem Rang `k` und Elterncode `rs`
besitzt eine ausgezeichnete Gerade mit zulässiger Maske. -/
theorem exists_growLine {G : Type} [Group G] [Finite G] {p : List ℕ} {rs : Code}
    {t : Code → ℕ → Bool} {vs : List ℕ} {k : ℕ} (hk : 0 < k) (hv : viable rs t = vs)
    (hg : HasShape G (p ++ [k])) (hpos : 0 < p.length) (hr : Ready p t rs)
    (hq : HasCode (G ⧸ series G p.length) rs) :
    ∃ a ∈ vs, HasBasis p k G (rs,[a]) := by
  obtain ⟨xs,hp⟩ := hq
  let φ := QuotientGroup.mk' (series G p.length)
  have hφ : Function.Surjective φ := QuotientGroup.mk'_surjective _
  have hc : Nat.card φ.ker = 2^k := by
    rw [show φ.ker = series G p.length from QuotientGroup.ker_mk' _]
    exact hg.last_layer.1
  obtain ⟨a,hav,hal⟩ :=
    hg.exists_growLine_over hk hg.layer_parent hpos φ hφ hc hp hr
  have ha : a ∈ vs := by
    rw [← hv]
    exact hav
  refine ⟨a,ha,G ⧸ series G p.length,inferInstance,hg.layer_parent,φ,xs,
    hφ,hc,hp,fun x hx => ?_⟩
  -- Die einzige nichtleere Teilsumme von `[a]` ist `a` selbst.
  have he : x = a := growLine_single_eq hx
  rw [he]
  exact hal

/-- Geprüfte Wege zwischen einzelnen Masken führen die ausgezeichnete Gerade
bei beliebigem positivem Rang `k` auf einen der Vertreter aus `roots`. -/
theorem exists_growRoot {G : Type} [Group G] [Finite G] {p : List ℕ} {rs : Code}
    {t : Code → ℕ → Bool} {vs : List ℕ} {as : Mark.LineTable} {z : BasisTree}
    {routes : List PlaneRoute} {roots : List ℕ} {k : ℕ} (hk : 0 < k)
    (hv : viable rs t = vs)
    (ha : GoodActions rs as) (hc : routesCheck z as routes = true)
    (hs : routes.map Prod.fst = vs.map (fun v => [v]))
    (hz : z.rows = roots.map (fun v => [v]))
    (hg : HasShape G (p ++ [k])) (hpos : 0 < p.length) (hr : Ready p t rs)
    (hq : HasCode (G ⧸ series G p.length) rs) :
    ∃ r ∈ roots, HasBasis p k G (rs,[r]) := by
  obtain ⟨a,hav,hb⟩ := exists_growLine hk hv hg hpos hr hq
  -- Die einelementige Basis ist Ausgangspunkt eines geprüften Weges.
  have hstart : [a] ∈ routes.map Prod.fst := by
    rw [hs]
    exact List.mem_map.mpr ⟨a,hav,rfl⟩
  -- Annahme: `routesCheck_sound` gilt für jeden Rang `k`. Die vorliegenden
  -- Auszüge zeigen nur die Anwendung mit Rang zwei, nicht die Signatur.
  obtain ⟨ds,hd,hds⟩ := routesCheck_sound hr.1 ha hc hstart hb
  rw [hz] at hd
  obtain ⟨r,hrr,he⟩ := List.mem_map.mp hd
  have he' : [r] = ds := he
  subst he'
  exact ⟨r,hrr,hds⟩

end Gruppen2048.PC
