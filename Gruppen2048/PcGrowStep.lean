module

public import Gruppen2048.PcGrowChoice
public import Gruppen2048.PcGrowValid
public import Gruppen2048.PcGrowRoot

/-!
# Schrittweise Wahl einer Basis bis zum Rang der letzten Schicht

Nach jeder Erweiterung kann man die erreichte Teilbasis durch einen
Bahnvertreter ersetzen. Die Projektion auf die Elterngruppe darf sich
dabei ändern. Die nächste Ergänzung verwendet den Maskenraum über der
neuen Projektion.
-/

@[expose] public section

namespace Gruppen2048.PC

theorem HasBasis.extendGrowFlag {G : Type} [Group G] [Finite G] {p : List ℕ}
    {rs : Code} {t : Code → ℕ → Bool} {bs vs : List ℕ} {k : ℕ}
    (h : HasBasis p k G (rs,bs)) (hg : HasShape G (p ++ [k]))
    (hpos : 0 < p.length) (hr : Ready p t rs) (hv : viable rs t = vs)
    (hb : ∀ a ∈ (combos bs).tail, a ∈ vs) (hlt : bs.length < k) :
    ∃ cs ∈ growFlag vs bs, HasBasis p k G (rs,cs) := by
  obtain ⟨H,_,hh,φ,xs,hφ,hk,hp,hl⟩ := h
  have hp' : Presents rs xs := hp
  obtain ⟨d,hz,hd,hfull⟩ := hg.exists_line_space hh hpos φ hφ hk hp' hr
  rw [hv] at hd hfull
  obtain ⟨cs,hcs,hsub⟩ := chooseGrowFlag hz (fun b h => (hd b h).1)
    (fun a ha => hfull a (hb a ha) (hl a ha)) hlt
  exact ⟨cs,hcs,H,inferInstance,hh,φ,xs,hφ,hk,hp',
    fun a ha => (hd a (hsub a ha)).2⟩

/-- Die Zeilen beschreiben alle Gruppen mit der angegebenen letzten Schicht
und diesem Elterncode. Die Zeilen dürfen kürzer als der Rang der Schicht sein. -/
def FlagCoverAt (p : List ℕ) (k : ℕ) (rs : Code) (rows : List (List ℕ)) : Prop :=
  ∀ {G : Type} [Group G] [Finite G], HasShape G (p ++ [k]) →
    HasCode (G ⧸ series G p.length) rs → ∃ bs ∈ rows, HasBasis p k G (rs,bs)

/-- Eine ganze Liste von Teilbasen lässt sich auf die Zielzeilen bringen. -/
def FlagTargets (rs : Code) (src dst : List (List ℕ)) : Prop :=
  ∀ {p : List ℕ} {k : ℕ} {G : Type} [Group G] {bs : List ℕ},
    bs ∈ src → HasBasis p k G (rs,bs) → ∃ cs ∈ dst, HasBasis p k G (rs,cs)

variable {p : List ℕ} {t : Code → ℕ → Bool} {rs : Code} {k : ℕ}
  {vs : List ℕ} {src dst rows : List (List ℕ)}

theorem FlagCoverAt.lines {as : Mark.LineTable} {z : BasisTree}
    {routes : List PlaneRoute} {roots : List ℕ} (hk : 0 < k) (hv : viable rs t = vs)
    (ha : GoodActions rs as) (hc : routesCheck z as routes = true)
    (hs : routes.map Prod.fst = vs.map (fun v => [v]))
    (hz : z.rows = roots.map (fun v => [v]))
    (hpos : 0 < p.length) (hr : Ready p t rs) :
    FlagCoverAt p k rs (roots.map (fun v => [v])) := by
  intro G _ _ hg hq
  obtain ⟨r,hrr,hb⟩ := exists_growRoot hk hv ha hc hs hz hg hpos hr hq
  exact ⟨[r],List.mem_map.mpr ⟨r,hrr,rfl⟩,hb⟩

theorem FlagTargets.routes {as : Mark.LineTable} {z : BasisTree}
    {routes : List PlaneRoute} (hb : Bounded rs) (ha : GoodActions rs as)
    (hc : routesCheck z as routes = true)
    (hs : routes.map Prod.fst = src) (hz : z.rows = dst) :
    FlagTargets rs src dst := by
  subst src dst
  intro p k G _ bs hm h
  exact routesCheck_sound hb ha hc hm h

theorem FlagTargets.append {ts : List (List ℕ)}
    (h : FlagTargets rs src dst) (h' : FlagTargets rs ts dst) :
    FlagTargets rs (src ++ ts) dst := by
  intro p k G _ bs hm hb
  rcases List.mem_append.mp hm with hs | ht
  · exact h hs hb
  · exact h' ht hb

theorem FlagTargets.nil : FlagTargets rs [] dst := by
  intro p k G _ bs hm
  simp at hm

theorem FlagCoverAt.next (h : FlagCoverAt p k rs rows) (hpos : 0 < p.length)
    (hr : Ready p t rs) (hv : viable rs t = vs)
    {j : ℕ} (hj : j < k) (hb : ∀ bs ∈ rows, GoodBasis j vs bs)
    (hw : ∀ bs ∈ rows, FlagTargets rs (growFlag vs bs) dst) :
    FlagCoverAt p k rs dst := by
  intro G _ _ hg hq
  obtain ⟨bs,hm,hh⟩ := h hg hq
  obtain ⟨he,hsub⟩ := hb bs hm
  obtain ⟨cs,hcs,hc⟩ := hh.extendGrowFlag hg hpos hr hv hsub (he ▸ hj)
  exact hw bs hm hcs hc

end Gruppen2048.PC
