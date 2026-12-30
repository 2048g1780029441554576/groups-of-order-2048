module

public import Gruppen2048.ChainSeries

/-!
# Zwei eindimensionale letzte Schichten in Klasse 5

Vorausgesetzt sind P₅ = 1, |P₃/P₄| = 2 und |P₄| = 2, die Schichten davor sind
beliebig. Entweder ist das Quadrieren auf P₃ nicht trivial (zyklischer Fall)
oder P₃ hat Exponent zwei (flacher Fall). Der Radikalteil N₀ besteht aus den
Elementen von P₂, deren Quadrate und Kommutatoren in P₄ liegen. Er ist abelsch
und charakteristisch, dafür genügt P₅ = 1 (`Five`). Im zyklischen Fall hat er in P₂ den Index zwei.
-/

@[expose] public section

namespace Gruppen2048.Fifth

open scoped commutatorElement
open LastPair ThirdSingle Chain

variable {G : Type} [Group G]

/-- Klasse höchstens fünf. -/
structure Five (G : Type) [Group G] : Prop where
  ends : series G 5 = ⊥

/-- Dazu zwei eindimensionale letzte Schichten. -/
structure Pair (G : Type) [Group G] : Prop extends Five G where
  three : (series G 4).relIndex (series G 3) = 2
  four : Nat.card (series G 4) = 2

/-- Zyklischer Fall. -/
def Cyc (G : Type) [Group G] : Prop := ∃ t ∈ series G 3, t ^ 2 ≠ 1

/-- Flacher Fall. -/
def Flat (G : Type) [Group G] : Prop := ∀ t ∈ series G 3, t ^ 2 = 1

theorem cyc_or_flat (G : Type) [Group G] : Cyc G ∨ Flat G := by
  by_cases h : Flat G
  · exact Or.inr h
  · left; unfold Flat at h; push Not at h; exact h

theorem square_bracket (x y : G) : ⁅x^2,y⁆ = ⁅x,⁅x,y⁆⁆ * ⁅x,y⁆^2 := by
  simp [commutatorElement_def, sq, mul_assoc]

theorem bracket_square_right (x y : G) : ⁅x,y^2⁆ = ⁅x,y⁆ * (y * ⁅x,y⁆ * y⁻¹) := by
  simp [commutatorElement_def, sq, mul_assoc]

theorem mul_bracket (a b g : G) : ⁅a*b,g⁆ = (a*⁅b,g⁆*a⁻¹) * ⁅a,g⁆ := by
  simp [commutatorElement_def, mul_assoc]

section Five

variable (h : Five G)
include h

theorem Five.central {z : G} (hz : z ∈ series G 4) (g : G) : Commute z g :=
  (Subgroup.mem_center_iff.mp (((series_succ_eq_bot_iff 4).mp h.ends).2 hz) g).symm

theorem Five.last_square {z : G} (hz : z ∈ series G 4) : z ^ 2 = 1 :=
  ((series_succ_eq_bot_iff 4).mp h.ends).1 z hz

/-- P₂ ist abelsch. -/
theorem Five.commutative {u v : G} (hu : u ∈ series G 2) (hv : v ∈ series G 2) : Commute u v :=
  (comm_second (i := 2) h.ends ⟨u,hu⟩ v hv).symm

/-- P₃ vertauscht mit P₁. -/
theorem Five.third_first {t u : G} (ht : t ∈ series G 3) (hu : u ∈ series G 1) : Commute t u := by
  have := br_first (i := 3) ht hu
  rw [h.ends,Subgroup.mem_bot] at this
  exact commutatorElement_eq_one_iff_commute.mp this

theorem Five.square_bracket {w : G} (hw : w ∈ series G 2) (g : G) : ⁅w^2,g⁆ = ⁅w,g⁆^2 := by
  have hc : Commute w ⁅w,g⁆ :=
    h.commutative hw (series_antitone (by decide : 2 ≤ 3) (br_mem hw g))
  rw [Fifth.square_bracket,commutatorElement_eq_one_iff_commute.mpr hc,one_mul]

/-- Der Radikalteil N₀ von P₂. -/
def radical : Subgroup G where
  carrier := {w | w ∈ series G 2 ∧ w^2 ∈ series G 4 ∧ ∀ g, ⁅w,g⁆ ∈ series G 4}
  one_mem' := ⟨one_mem _,by rw [one_pow]; exact one_mem _,fun g => by
    rw [commutatorElement_one_left]; exact one_mem _⟩
  mul_mem' := fun {a b} ⟨ha,ha2,hab⟩ ⟨hb,hb2,hbb⟩ => ⟨mul_mem ha hb,by
    rw [(h.commutative ha hb).mul_pow]; exact mul_mem ha2 hb2,fun g => by
    rw [mul_bracket]
    exact mul_mem ((inferInstance : (series G 4).Normal).conj_mem _ (hbb g) a) (hab g)⟩
  inv_mem' := fun {a} ⟨ha,ha2,hab⟩ => ⟨inv_mem ha,by rw [inv_pow]; exact inv_mem ha2,fun g => by
    have : ⁅a⁻¹,g⁆ = a⁻¹ * ⁅a,g⁆⁻¹ * a⁻¹⁻¹ := by simp [commutatorElement_def, mul_assoc]
    rw [this]
    exact (inferInstance : (series G 4).Normal).conj_mem _ (inv_mem (hab g)) _⟩

theorem mem_radical {w : G} : w ∈ radical h ↔
    w ∈ series G 2 ∧ w^2 ∈ series G 4 ∧ ∀ g, ⁅w,g⁆ ∈ series G 4 := Iff.rfl

theorem radical_le : radical h ≤ series G 2 := fun _ hw => hw.1

theorem third_le_radical : series G 3 ≤ radical h := fun _ hw =>
  ⟨series_antitone (by decide : 2 ≤ 3) hw,sq_mem hw,br_mem hw⟩

theorem radical_commute {u v : G} (hu : u ∈ radical h) (hv : v ∈ radical h) : Commute u v :=
  h.commutative hu.1 hv.1

/-- N₀ wird von jedem Isomorphismus erhalten. -/
theorem radical_map {H : Type} [Group H] (h' : Five H) (e : G ≃* H) :
    (radical h).map e.toMonoidHom = radical h' := by
  have key {A B : Type} [Group A] [Group B] (e : A ≃* B) (i : ℕ) (x : A) :
      e x ∈ series B i ↔ x ∈ series A i := by
    rw [← series_iso e i]
    exact Subgroup.mem_map_equiv.trans (by rw [e.symm_apply_apply])
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [show e x = e.toMonoidHom x from rfl,
    Subgroup.mem_map_iff_mem e.injective,mem_radical,mem_radical]
  change _ ↔ e x ∈ _ ∧ (e x)^2 ∈ _ ∧ _
  rw [key,← map_pow,key,e.surjective.forall]
  exact and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun g => by
    rw [← key e 4 ⁅x,g⁆,map_commutatorElement]; rfl))

instance radical_characteristic : (radical h).Characteristic :=
  Subgroup.characteristic_iff_map_eq.mpr (radical_map h h)

end Five

variable (h : Pair G)
include h

/-- Ein Element von P₃ mit Quadrat eins liegt im zyklischen Fall in P₄. -/
theorem Pair.cyc_fourth (hc : Cyc G) {c : G} (hm : c ∈ series G 3) (hs : c^2 = 1) :
    c ∈ series G 4 := by
  by_contra hn
  obtain ⟨t,ht,hq⟩ := hc
  have ht' : t ∉ series G 4 := fun hh => hq (h.last_square hh)
  have h1 := h.last_square (mul_mem_of_index h.three hm ht hn ht')
  rw [(h.third_first hm (series_antitone (by decide : 1 ≤ 3) ht)).mul_pow,hs,one_mul] at h1
  exact hq h1

/-- Erste Kopplung im zyklischen Fall: Das Quadrat bestimmt die Kommutatoren. -/
theorem Pair.cyc_bracket (hc : Cyc G) {w : G} (hw : w ∈ series G 2)
    (hs : w^2 ∈ series G 4) (g : G) : ⁅w,g⁆ ∈ series G 4 := by
  apply h.cyc_fourth hc (br_mem hw g)
  rw [← h.square_bracket hw g]
  exact commutatorElement_eq_one_iff_commute.mpr (h.central hs g)

/-- Im flachen Fall gibt es nichtzentrale Elemente in P₃. -/
theorem Pair.flat_bracket (hf : Flat G) : ∃ t ∈ series G 3, ∃ g : G, ⁅t,g⁆ ≠ 1 := by
  by_contra! hall
  have hle : series G 4 ≤ ⊥ := (generated (i := 3) _).mpr
    ⟨fun u => Subgroup.mem_bot.mpr (hf u u.property),
      fun u g => Subgroup.mem_bot.mpr (hall u u.property g)⟩
  have := h.four
  rw [le_bot_iff.mp hle] at this
  simp at this

/-- Im flachen Fall liegen die Quadrate von P₂ in der letzten Schicht. -/
theorem Pair.flat_square (hf : Flat G) {w : G} (hw : w ∈ series G 2) : w^2 ∈ series G 4 := by
  by_contra hn
  obtain ⟨t,ht,g,hg⟩ := h.flat_bracket hf
  have ht' : t ∉ series G 4 := fun hh =>
    hg (commutatorElement_eq_one_iff_commute.mpr (h.central hh g))
  have hm := mul_mem_of_index h.three (sq_mem hw) ht hn ht'
  have h1 : ⁅w^2,g⁆ = 1 := by rw [h.square_bracket hw g,hf _ (br_mem hw g)]
  have h2 := h.central hm g
  apply hg
  apply commutatorElement_eq_one_iff_commute.mpr
  have : t = (w^2)⁻¹ * (w^2*t) := by group
  rw [this]
  exact (commutatorElement_eq_one_iff_commute.mp h1).inv_left.mul_left h2

/-- Im zyklischen Fall vertauschen P₁ und P₂. -/
theorem Pair.cyc_second_first (hc : Cyc G) {w u : G} (hw : w ∈ series G 2)
    (hu : u ∈ series G 1) : Commute w u := by
  have key (g : G) : Commute w (g^2) := by
    apply commutatorElement_eq_one_iff_commute.mp
    rw [bracket_square_right]
    set c := ⁅w,g⁆ with hcdef
    have hc3 : c ∈ series G 3 := br_mem hw g
    have hcs : ⁅w^2,g⁆ = c^2 := h.square_bracket hw g
    have hc4 : (c^2)^2 = 1 := h.last_square (sq_mem hc3)
    have hconj : g*c*g⁻¹ = c * (c^2)⁻¹ := by
      by_cases hm : c ∈ series G 4
      · rw [h.last_square hm,inv_one,mul_one,(h.central hm g).symm.eq,mul_inv_cancel_right]
      have hw2 : w^2 ∉ series G 4 := fun hh => hm (h.cyc_bracket hc hw hh g)
      have hp := h.central (mul_mem_of_index h.three (sq_mem hw) hc3 hw2 hm) g
      have e1 : g*(w^2)*g⁻¹ = (c^2)⁻¹ * w^2 := by
        rw [← hcs,commutatorElement_def]; group
      have e2 : g*(w^2*c)*g⁻¹ = w^2*c := by rw [hp.symm.eq,mul_inv_cancel_right]
      have e3 : g*(w^2*c)*g⁻¹ = (g*(w^2)*g⁻¹)*(g*c*g⁻¹) := by group
      rw [e3,e1] at e2
      have hcc : Commute (w^2) (c^2) := h.commutative (pow_mem hw 2)
        (pow_mem (series_antitone (by decide : 2 ≤ 3) hc3) 2)
      have hcw : Commute (w^2) c := h.commutative (pow_mem hw 2)
        (series_antitone (by decide : 2 ≤ 3) hc3)
      have e4 : g*c*g⁻¹ = (w^2)⁻¹ * c^2 * (w^2*c) := by rw [← e2]; group
      rw [e4,mul_assoc,← mul_assoc (c^2),← hcc.eq,mul_assoc,inv_mul_cancel_left]
      rw [inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hc4)]
      group
    rw [hconj,← mul_assoc,← sq,mul_inv_cancel]
  have hle : series G 1 ≤ Subgroup.centralizer ({w} : Set G) := by
    rw [series_one_eq]
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨y,rfl⟩
    exact Subgroup.mem_centralizer_singleton_iff.mpr (key y).eq.symm
  exact (Subgroup.mem_centralizer_singleton_iff.mp (hle hu)).symm

/-- Im zyklischen Fall liegen die Kommutatoren der Frattinigruppe in P₄ (F = 0). -/
theorem Pair.cyc_first (hc : Cyc G) {u v : G} (hu : u ∈ series G 1) (hv : v ∈ series G 1) :
    ⁅u,v⁆ ∈ series G 4 := by
  have hm : ⁅u,v⁆ ∈ series G 3 := br_first hu hv
  apply h.cyc_fourth hc hm
  have h1 := Fifth.square_bracket u v
  rw [commutatorElement_eq_one_iff_commute.mpr (h.cyc_second_first hc (sq_mem hu) hv),
    commutatorElement_eq_one_iff_commute.mpr (h.third_first hm hu).symm,one_mul] at h1
  exact h1.symm

/-- Im zyklischen Fall entscheidet allein das Quadrat über N₀. -/
theorem cyc_mem_radical (hc : Cyc G) {w : G} (hw : w ∈ series G 2) :
    w ∈ radical h.toFive ↔ w^2 ∈ series G 4 :=
  ⟨fun hh => hh.2.1,fun hs => ⟨hw,hs,h.cyc_bracket hc hw hs⟩⟩

/-- Im flachen Fall entscheiden allein die Kommutatoren über N₀. -/
theorem flat_mem_radical (hf : Flat G) {w : G} (hw : w ∈ series G 2) :
    w ∈ radical h.toFive ↔ ∀ g, ⁅w,g⁆ ∈ series G 4 :=
  ⟨fun hh => hh.2.2,fun hs => ⟨hw,h.flat_square hf hw,hs⟩⟩

theorem radical_ne : ¬ series G 2 ≤ radical h.toFive := by
  intro hle
  have : series G 3 ≤ series G 4 := (generated (i := 2) _).mpr
    ⟨fun u => (hle u.property).2.1,fun u g => (hle u.property).2.2 g⟩
  have h2 := h.three
  rw [Subgroup.relIndex_eq_one.mpr this] at h2
  exact absurd h2 (by decide)

theorem radical_index (hp : ∀ u ∈ series G 2, ∀ v ∈ series G 2, u ∉ radical h.toFive → v ∉ radical h.toFive →
    u*v ∈ radical h.toFive) : (radical h.toFive).relIndex (series G 2) = 2 := by
  obtain ⟨a,ha,hna⟩ := not_le_iff_exists_mem_notMem.mp (radical_ne h)
  apply Subgroup.index_eq_two_iff.mpr
  refine ⟨⟨a,ha⟩,fun b => ?_⟩
  simp only [Subgroup.mem_subgroupOf,Subgroup.coe_mul]
  by_cases hb : (b : G) ∈ radical h.toFive
  · refine Or.inr ⟨hb,fun hh => hna ?_⟩
    exact ((radical h.toFive).mul_mem_cancel_left hb).mp hh
  · exact Or.inl ⟨hp _ b.property _ ha hb hna,hb⟩

/-- Im zyklischen Fall hat N₀ den Index zwei in P₂. -/
theorem cyc_index (hc : Cyc G) : (radical h.toFive).relIndex (series G 2) = 2 := by
  apply radical_index h
  intro u hu v hv hnu hnv
  rw [cyc_mem_radical h hc hu] at hnu
  rw [cyc_mem_radical h hc hv] at hnv
  rw [cyc_mem_radical h hc (mul_mem hu hv),(h.commutative hu hv).mul_pow]
  exact mul_mem_of_index h.three (sq_mem hu) (sq_mem hv) hnu hnv

end Gruppen2048.Fifth
