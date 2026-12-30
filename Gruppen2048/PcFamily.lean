module

public import Gruppen2048.PcNormal
public import Gruppen2048.PcShapeLift
public import Gruppen2048.PcSolutions

/-!
Von der vollständigen Lösung des linearen Systems zu sämtlichen zentralen
Erweiterungen. Die Normierung wählt die Hebungen der Erzeuger. Andere
Automorphismen der Elterngruppe können noch zu Isomorphismen führen.
-/

@[expose] public section

namespace Gruppen2048.PC

def HasCode (G : Type) [Group G] (rs : Code) := ∃ xs : List G, Presents rs xs

def normalBits (rs : Code) := solutions rs (pivots rs)

def family (rs : Code) := (normalBits rs).map (liftCode rs)

variable {G H : Type} [Group G] [Group H] {xs : List H} {rs ss : Code} {p : List ℕ}

theorem Presents.finite (hp : Presents rs xs) : Finite H :=
  Finite.of_surjective _ hp.bij.2

theorem Presents.card (hp : Presents rs xs) : Nat.card H = 2 ^ rs.length :=
  (Nat.card_congr hp.indexEquiv.symm).trans (Nat.card_fin _)

theorem HasCode.iso (hc : HasCode G rs) (e : G ≃* H) : HasCode H rs := by
  obtain ⟨_, hp⟩ := hc
  exact ⟨_, hp.map_equiv e⟩

theorem HasCode.equiv (hg : HasCode G rs) (hh : HasCode H rs) : Nonempty (G ≃* H) := by
  obtain ⟨_, hg⟩ := hg
  obtain ⟨_, hh⟩ := hh
  exact ⟨hg.mulEquiv hh⟩

theorem family_sound (hb : Bounded rs) (hm : ss ∈ family rs) :
    Bounded ss ∧ LiftOf rs ss ∧ Realizes ss := by
  obtain ⟨b,hb',rfl⟩ := List.mem_map.mp hm
  exact ⟨liftCode_bounded hb b, liftCode_ok rs b, ((mem_solutions hb b _).mp hb').2.1⟩

theorem Presents.normal_extension (hp : Presents rs xs) (hb : Bounded rs)
    (π : G →* H) (hπ : Function.Surjective π) (z : G) (hz : z ≠ 1)
    (hc : z ∈ Subgroup.center G) (hk : ∀ u : G, π u = 1 ↔ u = 1 ∨ u = z) :
    ∃ b ∈ normalBits rs, ∃ ys : List G, Presents (liftCode rs b) (ys ++ [z]) := by
  obtain ⟨ys,b,_,hq⟩ := hp.exists_extension_bits hb π hπ z hz hc hk
  obtain ⟨u,_,hu,hp'⟩ := hq.normalize hb hc (Extension.square π z hk hz)
  have hl : b.val < 2 ^ liftSize rs := by rw [liftSize_eq hb]; exact b.isLt
  refine ⟨_,(mem_solutions hb _ _).mpr ⟨Nat.xor_lt_two_pow hl (delta_lt rs u),?_,hu⟩,_,hp'⟩
  exact ⟨G, _, _, hp'⟩

theorem family_iff (hp : Presents rs xs) (hb : Bounded rs) :
    (∃ ss ∈ family rs, HasCode G ss) ↔
      ∃ (π : G →* H) (z : G), Function.Surjective π ∧ z ≠ 1 ∧
        z ∈ Subgroup.center G ∧ (∀ u : G, π u = 1 ↔ u = 1 ∨ u = z) := by
  constructor
  · rintro ⟨ss,hm,zs,hq⟩
    exact (hp.exists_liftOf_iff hb).mp ⟨ss,zs,(family_sound hb hm).2.1,hq⟩
  · rintro ⟨π,z,hπ,hz,hc,hk⟩
    obtain ⟨b,hm,ys,hq⟩ := hp.normal_extension hb π hπ z hz hc hk
    exact ⟨_,List.mem_map.mpr ⟨_,hm,rfl⟩,_,hq⟩

theorem kernel_pair {N : Subgroup G} [N.Normal] (hn : Nat.card N = 2) :
    ∃ z : G, z ≠ 1 ∧ z ∈ Subgroup.center G ∧
      (∀ u : G, QuotientGroup.mk' N u = 1 ↔ u = 1 ∨ u = z) := by
  obtain ⟨z,hz,h⟩ := (Nat.card_eq_two_iff' (1 : N)).mp hn
  refine ⟨z, fun he => hz ?_, le_center_of_natCard_eq_two hn z.property, ?_⟩
  · exact Subtype.ext he
  intro u
  rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
  constructor
  · intro hu
    by_cases h1 : u = 1
    · exact Or.inl h1
    · exact Or.inr (congrArg Subtype.val
        (h ⟨u,hu⟩ (fun he => h1 (congrArg Subtype.val he))))
  · rintro (rfl | rfl)
    · exact N.one_mem
    · exact z.property

theorem HasShape.from_parent [Finite G] (hg : HasShape G (p ++ [1])) (hb : Bounded rs)
    (hp : HasCode (G ⧸ series G p.length) rs) : ∃ ss ∈ family rs, HasCode G ss := by
  obtain ⟨xs,hp⟩ := hp
  obtain ⟨z,hz,hc,hk⟩ := kernel_pair hg.last.1
  exact (family_iff hp hb).mpr ⟨_, z, QuotientGroup.mk'_surjective _, hz, hc, hk⟩

/-- Nur der Test des neuen letzten Glieds trennt die Nachfolger von den
übrigen zentralen Erweiterungen der Elternklasse. -/
theorem HasShape.parent_family_iff [Finite G] (hh : HasShape H p) (hp : Presents rs xs)
    (hb : Bounded rs) :
    (HasShape G (p ++ [1]) ∧ HasCode (G ⧸ series G p.length) rs) ↔
    series G p.length ≠ ⊥ ∧ ∃ ss ∈ family rs, HasCode G ss := by
  have := hp.finite
  constructor
  · rintro ⟨hg,hc⟩
    refine ⟨?_, hg.from_parent hb hc⟩
    intro he
    have := hg.last.1
    rw [he, Subgroup.card_bot] at this
    contradiction
  · rintro ⟨hne,h⟩
    obtain ⟨π,z,hπ,hz,_,hk⟩ := (family_iff hp hb).mp h
    have hc := Extension.kernel_card π z hk hz
    have hg := (hh.lift_iff π hπ hc).mpr hne
    obtain ⟨e⟩ := hg.parent_equiv hh π hπ hc
    exact ⟨hg, HasCode.iso ⟨_,hp⟩ e.symm⟩

end Gruppen2048.PC
