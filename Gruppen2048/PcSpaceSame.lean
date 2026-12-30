module

public import Gruppen2048.PcSpaceWalk
public import Gruppen2048.PcSpaceMove

/-! Zwei zulässige Unterräume für dieselbe Gruppe liegen in einer Bahn.
Man vergleicht die Projektionen auf dieselbe markierte Elterngruppe und
verfolgt den Wechsel der Erzeuger auf allen eindimensionalen Faktoren. -/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

theorem CompleteSteps.same_space {e k : ℕ} {I : Type} {rs : Code} {bs p ys zs : List ℕ}
    {gs : Mark.Moves} {A : I → Vec (e+1) →ₗ[F] Vec (e+1)} {t : Code → ℕ → Bool}
    {U W : Space.Plane (e+1)}
    (hs : CompleteSteps rs bs gs A) (hc : HoleChart e bs (viable rs t))
    (hm : Mark.Marked p rs gs) (hr : Ready p t rs) (hpos : 0 < p.length)
    (hf : ∀ a : Space.rightGroup A, a.val (unit 0) = unit 0)
    (hu : ValidSpace k U) (hw : ValidSpace k W)
    (hy : RealizesSpace bs ys U) (hz : RealizesSpace bs zs W)
    (hyl : ys.length = k) (hzl : zs.length = k)
    {G : Type} [Group G] [Finite G] (hg : HasShape G (p ++ [k]))
    (hq : HasBasis p k G (rs,ys)) (hq' : HasBasis p k G (rs,zs)) :
    ∃ a : Space.rightGroup A, ∀ x, x ∈ U ↔ a.val x ∈ W := by
  obtain ⟨H,_,hh,xs,hp⟩ := hm.sound
  have bys := hy.good hc hu hyl
  have bzs := hz.good hc hw hzl
  obtain ⟨φ,hφ,hkφ,hb⟩ := hq.factors hp hh hpos hr hg bys
  obtain ⟨χ,hχ,hkχ,hd⟩ := hq'.factors hp hh hpos hr hg bzs
  obtain ⟨ws,hws,he⟩ := (hg.layer_unmarked_iff hg hh hpos χ hχ hkχ φ hφ hkφ hp hr).mp
    ⟨MulEquiv.refl G⟩
  obtain ⟨a,_,hline⟩ := hs.walk_space (hm.full hp hws) hp
  refine ⟨a,space_image_iff a.val (hu.1.trans hw.1.symm) ?_⟩
  intro x hx
  by_cases hx0 : x = 0
  · rw [hx0,map_zero]
    exact W.zero_mem
  have hxe : x ≠ unit 0 := fun h => hu.2 (h ▸ hx)
  have hyx := (hy.lines hc hu hyl (encode bs x)).mpr ⟨x,hx,hx0,rfl⟩
  have hava := bys.admissible hyx
  have hφx := (hb _ hava.1 hava.2).mpr hyx
  have ht : a.val x ≠ 0 := fun h => hx0 (a.val.injective (h.trans (map_zero a.val).symm))
  have hl : a.val x ≠ unit 0 := fun h => hxe (a.val.injective (h.trans (hf a).symm))
  have hv := List.mem_filter.mp ((hc.mem _).mpr ⟨a.val x,ht,hl,rfl⟩)
  have hχx := (he _ hv.1 hv.2).mpr (hline x hφx)
  have hax := (hd _ hv.1 hv.2).mp hχx
  obtain ⟨y,hy',_,hye⟩ := (hz.lines hc hw hzl _).mp hax
  exact hc.inj hye ▸ hy'

end Gruppen2048.PC.Plane
