module

public import Gruppen2048.FifthAdm
public import Gruppen2048.FifthFiber

/-! Isomorphietypen zulässiger Erweiterungen sind Bahnen der Paare, die die Fahne N₀ > P₃ > P₄ erhalten. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth

open Ext State

variable {Q A : Type} [Group Q] [AddCommGroup A] {φ : Q →* AddAut A} {μ ν : A →+ ZMod 2}
  {c : Q} {us xs : Set Q}

theorem iso_of_edge (g : pairs φ) (f f' : cocycles φ) (c : Q → A) (hc : c 1 = 0)
    (h : ∀ x y, f'.val x y - (g • f).val x y = edge φ c x y) :
    ∃ e : Ext f ≃* Ext f', ∀ u : Ext f, u.x = 1 → (e u).x = 1 ∧ (e u).a = g.val.2 u.a := by
  let e : Ext f →* Ext f' := {
    toFun u := ⟨g.val.2 u.a - c (g.val.1 u.x),g.val.1 u.x⟩
    map_one' := Ext.ext (by simp [hc]) (by simp)
    map_mul' u v := by
      refine Ext.ext ?_ (map_mul g.val.1 _ _)
      have he := h (g.val.1 u.x) (g.val.1 v.x)
      rw [move_val,MulEquiv.symm_apply_apply,MulEquiv.symm_apply_apply,sub_eq_iff_eq_add] at he
      simp only [mul_a,mul_x,map_add,map_sub,map_mul,he,edge,pair_eq]
      abel }
  have hb : Function.Bijective e := by
    constructor
    · intro u v he
      have hx : u.x = v.x := g.val.1.injective (congrArg Ext.x he)
      have ha : g.val.2 u.a - c (g.val.1 u.x) = g.val.2 v.a - c (g.val.1 v.x) := congrArg Ext.a he
      rw [hx] at ha
      exact Ext.ext (g.val.2.injective (sub_left_injective ha)) hx
    · intro v
      refine ⟨⟨g.val.2.symm (v.a + c v.x),g.val.1.symm v.x⟩,Ext.ext ?_ ?_⟩
      · change g.val.2 (g.val.2.symm _) - c (g.val.1 (g.val.1.symm v.x)) = v.a
        rw [AddEquiv.apply_symm_apply,MulEquiv.apply_symm_apply,add_sub_cancel_right]
      · exact MulEquiv.apply_symm_apply _ _
  refine ⟨MulEquiv.ofBijective e hb,fun u hu => ?_⟩
  change g.val.1 u.x = 1 ∧ g.val.2 u.a - c (g.val.1 u.x) = _
  rw [hu,map_one,hc,sub_zero]; exact ⟨rfl,rfl⟩

theorem iso_of_pair {g : pairs φ} {f f' : cocycles φ} (h : g • (QuotientAddGroup.mk f : Classes φ) = QuotientAddGroup.mk f') :
    ∃ e : Ext f ≃* Ext f', ∀ u : Ext f, u.x = 1 → (e u).x = 1 ∧ (e u).a = g.val.2 u.a := by
  rw [move_mk,QuotientAddGroup.eq] at h
  obtain ⟨c,hc,he⟩ := h
  refine iso_of_edge g f f' c hc fun x y => ?_
  rw [← he,sub_eq_neg_add]; rfl

/-- Paare, die ker μ und ker μ ∩ ker ν erhalten. -/
def Flag (φ : Q →* AddAut A) (μ ν : A →+ ZMod 2) : Subgroup (pairs φ) where
  carrier := {g | (∀ a, μ a = 0 ↔ μ (g.val.2 a) = 0) ∧ ∀ a, (μ a = 0 ∧ ν a = 0) ↔ (μ (g.val.2 a) = 0 ∧ ν (g.val.2 a) = 0)}
  one_mem' := ⟨fun _ => Iff.rfl,fun _ => Iff.rfl⟩
  mul_mem' := fun {a b} ha hb => ⟨fun x => (hb.1 x).trans (ha.1 _),fun x => (hb.2 x).trans (ha.2 _)⟩
  inv_mem' := fun {g} hg => by
    have e (a : A) : g.val.2 ((g⁻¹).val.2 a) = a := g.val.2.apply_symm_apply a
    exact ⟨fun a => by rw [hg.1 ((g⁻¹).val.2 a),e],fun a => by rw [hg.2 ((g⁻¹).val.2 a),e]⟩

theorem series_mem {G H : Type} [Group G] [Group H] (e : G ≃* H) (i : ℕ) (x : G) : e x ∈ series H i ↔ x ∈ series G i := by
  rw [← series_iso e i]; exact Subgroup.mem_map_iff_mem (f := e.toMonoidHom) e.injective

/-- Das Paar einer Isomorphie zulässiger Erweiterungen erhält die Fahne. -/
theorem flag_of_adm {g : pairs φ} {f f' : cocycles φ} (hf : Adm f μ ν) (hf' : Adm f' μ ν)
    (h : g • (QuotientAddGroup.mk f : Classes φ) = QuotientAddGroup.mk f') : g ∈ Flag φ μ ν := by
  obtain ⟨e,he⟩ := iso_of_pair h
  have key (a : A) := he (incHom f (.ofAdd a)) rfl
  constructor
  · intro a
    rw [← inc_third f μ,← hf.three,← series_mem e 3,hf'.three]
    obtain ⟨k1,k2⟩ := key a
    exact ⟨fun h => k2 ▸ h.2,fun h => ⟨k1,k2 ▸ h⟩⟩
  · intro a
    rw [← inc_fourth f μ ν,← hf.four,← series_mem e 4,hf'.four]
    obtain ⟨k1,k2⟩ := key a
    exact ⟨fun h => k2 ▸ h.2,fun h => ⟨k1,k2 ▸ h⟩⟩

theorem adm_move {g : pairs φ} (hg : g ∈ Flag φ μ ν) {f f' : cocycles φ} (hf : Adm f μ ν)
    (h : g • (QuotientAddGroup.mk f : Classes φ) = QuotientAddGroup.mk f') : Adm f' μ ν := by
  obtain ⟨e,he⟩ := iso_of_pair h
  have hker (u : Ext f) : (e u).x = 1 ↔ u.x = 1 := by
    refine ⟨fun h1 => ?_,fun h1 => (he u h1).1⟩
    have h2 := (he (incHom f (.ofAdd (g.val.2.symm (e u).a))) rfl)
    have : e (incHom f (.ofAdd (g.val.2.symm (e u).a))) = e u :=
      Ext.ext (h2.2.trans (g.val.2.apply_symm_apply _)) (h2.1.trans h1.symm)
    rw [← e.injective this]; rfl
  refine ⟨fun v hv => ?_,?_,?_⟩
  · obtain ⟨u,rfl⟩ := e.surjective v
    exact (series_mem e 2 u).mpr (hf.two ((hker u).mp hv))
  · ext v
    obtain ⟨u,rfl⟩ := e.surjective v
    rw [series_mem,hf.three]
    constructor
    · rintro ⟨h1,h2⟩; exact ⟨(he u h1).1,by rw [(he u h1).2]; exact (hg.1 _).mp h2⟩
    · rintro ⟨h1,h2⟩
      have h1 := (hker u).mp h1
      exact ⟨h1,(hg.1 _).mpr (by rw [← (he u h1).2]; exact h2)⟩
  · ext v
    obtain ⟨u,rfl⟩ := e.surjective v
    rw [series_mem,hf.four]
    constructor
    · rintro ⟨h1,h2⟩; exact ⟨(he u h1).1,by rw [(he u h1).2]; exact (hg.2 _).mp h2⟩
    · rintro ⟨h1,h2⟩
      have h1 := (hker u).mp h1
      exact ⟨h1,(hg.2 _).mpr (by rw [← (he u h1).2]; exact h2)⟩

/-- Zulässige Klassen. -/
def AdmC (μ ν : A →+ ZMod 2) (c : Classes φ) : Prop := ∃ f : cocycles φ, QuotientAddGroup.mk f = c ∧ Adm f μ ν

theorem admC_mk (f : cocycles φ) : AdmC μ ν (QuotientAddGroup.mk f : Classes φ) ↔ Adm f μ ν := by
  refine ⟨?_,fun h => ⟨f,rfl,h⟩⟩
  rintro ⟨f',h,h'⟩
  exact adm_move (one_mem _) h' (by rw [one_smul,h])

/-- Vollständige, wiederholungsfreie Liste zulässiger Erweiterungen. -/
theorem types_of_cnt (B : Base Q c us xs) (T : Tri φ μ ν) {n : ℕ} (h : Cnt (Flag φ μ ν) {c : Classes φ | AdmC μ ν c} n) :
    ∃ l : List (cocycles φ), l.length = n ∧ (∀ f ∈ l, Adm (φ := φ) f μ ν) ∧ l.Pairwise (fun f f' : cocycles φ => ¬ Nonempty (Ext f ≃* Ext f')) ∧
      ∀ f : cocycles φ, Adm f μ ν → ∃ f' ∈ l, Nonempty (Ext f' ≃* Ext f) := by
  obtain ⟨l,h1,h2,h3,h4⟩ := h
  have hs : ∀ c : Classes φ, ∃ f : cocycles φ, QuotientAddGroup.mk f = c := QuotientAddGroup.mk_surjective
  choose s hs using hs
  have ha (c : Classes φ) (hc : c ∈ l) : Adm (s c) μ ν := (admC_mk _).mp (by rw [hs]; exact h2 c hc)
  refine ⟨l.map s,by rw [List.length_map,h1],?_,?_,fun f hf => ?_⟩
  · intro f hf
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hf; exact ha c hc
  · rw [List.pairwise_map]
    refine h3.imp_of_mem fun {c d} hc hd hn hi => ?_
    obtain ⟨g,hg⟩ := (iso_iff_orbit ((ha c hc).good B T) ((ha d hd).good B T)).mp hi
    have := flag_of_adm (ha c hc) (ha d hd) hg
    rw [hs,hs] at hg
    exact hn g this hg
  · obtain ⟨c,hc,g,hg,h5⟩ := h4 (QuotientAddGroup.mk f) ⟨f,rfl,hf⟩
    exact ⟨_,List.mem_map_of_mem hc,(iso_iff_orbit ((ha c hc).good B T) (hf.good B T)).mpr ⟨g,by rw [hs]; exact h5⟩⟩

end Gruppen2048.Fifth
