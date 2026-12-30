module

public import Gruppen2048.PcSpaceGeneralLabels
public import Gruppen2048.PcSpaceMove
public import Gruppen2048.PcSpaceWalk

/-!
# Unterräume außerhalb einem ausgeschlossenen Unterraum

Die Aussagen über zulässige Unterräume werden hier von einer ausgeschlossenen
Geraden auf eine ausgeschlossene Ebene übertragen. Die Ebene ist der Kern von
`Space.dropTwo e`, und ein Unterraum ist zulässig, wenn er diesen Kern nur in
der Null trifft. Solche Unterräume liefern gute Basen, sind mit dem Wechsel der
Präsentation verträglich und liegen für dieselbe Gruppe in einer Bahn.
-/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

/-- Eine Kombination ist die Null oder eine nichtleere Teilsumme. -/
private theorem general_mem_combos_iff (l : List ℕ) (a : ℕ) :
    a ∈ combos l ↔ a = 0 ∨ a ∈ (combos l).tail := by
  have h : a ∈ combos l ↔ a ∈ 0 :: (combos l).tail :=
    iff_of_eq (congrArg (fun m : List ℕ => a ∈ m) (combos_eq_zero_cons_tail l))
  exact h.trans List.mem_cons

/-- Hat eine Liste so viele verschiedene Werte wie Einträge,
so ist sie wiederholungsfrei. -/
private theorem general_nodup_of_card {l : List ℕ}
    (h : l.toFinset.card = l.length) : l.Nodup := by
  have hlen : l.dedup.length = l.length := by
    rw [← List.card_toFinset]
    exact h
  have he : l.dedup = l := (List.dedup_sublist l).eq_of_length hlen
  exact List.dedup_eq_self.mp he

/-- Ein Unterraum vom Rang `k` über dem Zweierkörper hat `2^k` Elemente. -/
private theorem general_natCard_of_rank {d k : ℕ} {U : Space.Plane d}
    (hk : Space.rankOf U = k) : Nat.card U = 2 ^ k := by
  have hd : Module.finrank F U = k := hk
  have hF : Nat.card F = 2 := Nat.card_zmod 2
  have h : Nat.card U = Nat.card F ^ Module.finrank F U :=
    Module.natCard_eq_pow_finrank (K := F)
  rw [h, hF, hd]

/-- Bei injektiver Kodierung sind die Kombinationen einer Liste passender
Länge paarweise verschieden. -/
private theorem general_combos_nodup {d k : ℕ} {bs ys : List ℕ} {U : Space.Plane d}
    (hr : RealizesSpace bs ys U) (hi : Function.Injective (encode (d := d) bs))
    (hk : Space.rankOf U = k) (hl : ys.length = k) :
    (combos ys).Nodup := by
  have hU : Nat.card U = 2 ^ k := general_natCard_of_rank hk
  letI : Fintype U := Fintype.ofFinite U
  have hinj : Function.Injective (fun x : U => encode bs x.1) := by
    intro x y h
    exact Subtype.ext (hi h)
  -- Die Werte der Liste sind das Bild des Unterraums.
  have himg : (combos ys).toFinset =
      Finset.univ.image (fun x : U => encode bs x.1) := by
    ext a
    constructor
    · intro ha
      obtain ⟨x, hx, he⟩ := (hr a).mp (List.mem_toFinset.mp ha)
      exact Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, he⟩
    · intro ha
      obtain ⟨x, _, he⟩ := Finset.mem_image.mp ha
      exact List.mem_toFinset.mpr ((hr a).mpr ⟨x.1, x.2, he⟩)
  apply general_nodup_of_card
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    ← Nat.card_eq_fintype_card, hU, combos_length, hl]

/-- Die nichtleeren Teilsummen sind genau die Bilder der von null
verschiedenen Vektoren des Unterraums. -/
theorem RealizesSpace.general_lines {d k : ℕ} {K : Space.Plane d} {bs vs ys : List ℕ} {U : Space.Plane d}
    (hr : RealizesSpace bs ys U) (hc : GeneralChart K bs vs) (hu : GeneralValid K k U)
    (hl : ys.length = k) (a : ℕ) :
    a ∈ (combos ys).tail ↔ ∃ x : Vec d, x ∈ U ∧ x ≠ 0 ∧ encode bs x = a := by
  have hn : (combos ys).Nodup := general_combos_nodup hr hc.inj hu.1 hl
  have hz : 0 ∉ (combos ys).tail := (combos_nodup_iff ys).mp hn
  have h0 : encode bs (0 : Vec d) = 0 := encode_zero bs hc.len
  constructor
  · intro ha
    obtain ⟨x, hx, he⟩ :=
      (hr a).mp ((general_mem_combos_iff ys a).mpr (Or.inr ha))
    refine ⟨x, hx, ?_, he⟩
    intro hx0
    -- Der Nullvektor würde die Null als nichtleere Teilsumme liefern.
    have ha0 : a = 0 := by
      rw [← he, hx0]
      exact h0
    rw [ha0] at ha
    exact hz ha
  · rintro ⟨x, hx, hne, he⟩
    have hm : a ∈ combos ys := (hr a).mpr ⟨x, hx, he⟩
    rcases (general_mem_combos_iff ys a).mp hm with ha0 | ht
    · exact absurd (hc.inj (he.trans (ha0.trans h0.symm))) hne
    · exact ht

/-- Eine Liste passender Länge, die einen Unterraum außerhalb der
ausgeschlossenen Ebene beschreibt, ist eine gute Basis. -/
theorem RealizesSpace.general_good {d k : ℕ} {K : Space.Plane d} {bs vs ys : List ℕ} {U : Space.Plane d}
    (hr : RealizesSpace bs ys U) (hc : GeneralChart K bs vs) (hu : GeneralValid K k U)
    (hl : ys.length = k) :
    GoodBasis k vs ys := by
  refine ⟨hl, ?_⟩
  intro a ha
  obtain ⟨x, hx, hne, he⟩ := (RealizesSpace.general_lines hr hc hu hl a).mp ha
  -- Von null verschiedene Vektoren des Unterraums liegen nicht in der Ebene.
  exact (hc.mem a).mpr ⟨x, hne, GeneralValid.outside hu hx hne, he⟩

/-- Ein mit den Präsentationen verträglicher Basiswechsel, der `U` auf `W`
abbildet, überführt eine Basis zu `U` in eine Basis zu `W`. -/
theorem Carries.general_transport {d k : ℕ} {K : Space.Plane d} {p bs vs ys zs : List ℕ} {rs : Code}
    {U W : Space.Plane d} {a : BasisChange d}
    (ht : Carries rs bs a.toLinearMap) (hc : GeneralChart K bs vs)
    (hu : GeneralValid K k U) (hw : GeneralValid K k W) (hy : RealizesSpace bs ys U)
    (hz : RealizesSpace bs zs W) (hyl : ys.length = k) (hzl : zs.length = k)
    (he : ∀ x, x ∈ U ↔ a x ∈ W) {G : Type} [Group G]
    (hb : HasBasis p k G (rs,ys)) : HasBasis p k G (rs,zs) := by
  obtain ⟨H,j,hh,φ,xs,hs,hk,hp,hl⟩ := hb
  obtain ⟨ws,hw',hmove⟩ := ht hp
  refine ⟨H,j,hh,φ,ws,hs,hk,hw',?_⟩
  intro v hv
  obtain ⟨y,hwy,hy0,hyv⟩ := (hz.general_lines hc hw hzl v).mp hv
  -- Jeder Vektor aus `W` kommt von einem Vektor aus `U`.
  obtain ⟨x,rfl⟩ := a.surjective y
  have hx : x ≠ 0 := fun h => hy0 (by rw [h,map_zero])
  have hm := (hy.general_lines hc hu hyl (encode bs x)).mpr ⟨x,(he x).mpr hwy,hx,rfl⟩
  rw [← hyv]
  exact hmove x (hl _ hm)

/-- Zwei Unterräume außerhalb der ausgeschlossenen Ebene, die zu derselben
Gruppe gehören, liegen in einer Bahn, sofern die Wirkung die Ebene erhält. -/
theorem CompleteSteps.same_general {d k : ℕ} {K : Space.Plane d} {I : Type} {rs : Code} {bs p ys zs : List ℕ}
    {gs : Mark.Moves} {A : I → Vec d →ₗ[F] Vec d} {t : Code → ℕ → Bool}
    {U W : Space.Plane d}
    (hs : CompleteSteps rs bs gs A) (hc : GeneralChart K bs (viable rs t))
    (hm : Mark.Marked p rs gs) (hr : Ready p t rs) (hpos : 0 < p.length)
    (hf : ∀ a : Space.rightGroup A, ∀ x,
      a.val x ∈ K ↔ x ∈ K)
    (hu : GeneralValid K k U) (hw : GeneralValid K k W)
    (hy : RealizesSpace bs ys U) (hz : RealizesSpace bs zs W)
    (hyl : ys.length = k) (hzl : zs.length = k)
    {G : Type} [Group G] [Finite G] (hg : HasShape G (p ++ [k]))
    (hq : HasBasis p k G (rs,ys)) (hq' : HasBasis p k G (rs,zs)) :
    ∃ a : Space.rightGroup A, ∀ x, x ∈ U ↔ a.val x ∈ W := by
  obtain ⟨H,_,hh,xs,hp⟩ := hm.sound
  have bys := hy.general_good hc hu hyl
  have bzs := hz.general_good hc hw hzl
  -- Beide Basen liefern Projektionen auf dieselbe markierte Elterngruppe.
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
  have hxe : x ∉ K := GeneralValid.outside hu hx hx0
  have hyx := (hy.general_lines hc hu hyl (encode bs x)).mpr ⟨x,hx,hx0,rfl⟩
  have hava := bys.admissible hyx
  have hφx := (hb _ hava.1 hava.2).mpr hyx
  -- Auch das Bild ist von null verschieden und liegt außerhalb der Ebene.
  have ht : a.val x ≠ 0 := fun h => hx0 (a.val.injective (h.trans (map_zero a.val).symm))
  have hl : a.val x ∉ K := fun h => hxe ((hf a x).mp h)
  have hv := List.mem_filter.mp ((hc.mem _).mpr ⟨a.val x,ht,hl,rfl⟩)
  have hχx := (he _ hv.1 hv.2).mpr (hline x hφx)
  have hax := (hd _ hv.1 hv.2).mp hχx
  obtain ⟨y,hy',_,hye⟩ := (hz.general_lines hc hw hzl _).mp hax
  exact hc.inj hye ▸ hy'

end Gruppen2048.PC.Plane
