module

public import Gruppen2048.FifthKern
public import Gruppen2048.FifthProfile

/-! Schlusssatz je Kern: Zahl der Isomorphietypen der Ordnung 2048 mit P₃/P₄ und P₄ der Ordnung zwei, P₅ = 1, und G/N₀ ≅ Q. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth.Sym

open PC Ext Descent State Fifth.Full LastPair ThirdSingle Chain
open scoped commutatorElement

/-- G hat Klasse fünf mit zwei eindimensionalen letzten Schichten, und G/N₀ hat die Darstellung rs. -/
def Over (rs : Code) (G : Type) [Group G] : Prop := ∃ h : Pair G, ∃ zs : List (G ⧸ radical h.toFive), PC.Presents rs zs

theorem Over.iso {rs : Code} {G H : Type} [Group G] [Group H] (e : G ≃* H) : Over rs G → Over rs H := by
  rintro ⟨h,zs,hz⟩
  have h5 := good_iso h.toFive e
  have h' : Pair H := ⟨h5,by
    rw [← series_iso e 4,← series_iso e 3]
    exact (Subgroup.relIndex_map_map_of_injective _ _ e.injective).trans h.three,by
    rw [← series_iso e 4,← Nat.card_congr ((series G 4).equivMapOfInjective _ e.injective).toEquiv]; exact h.four⟩
  exact ⟨h',_,hz.map_equiv (QuotientGroup.congr _ _ e (radical_map h.toFive h'.toFive e))⟩

variable {Q : Type} [Group Q] [Finite Q] {rs : Code} {xs : List Q} {gs : List ℕ} {J m L e : ℕ} {UP UB UA : List UC} {w1 : List (List ℕ)} {w2 : ℕ × ℕ}
  (K : Core rs gs J m UP UB L e UA w1 w2) (hp : PC.Presents rs xs)

include K in
theorem over_of {A : Type} [AddCommGroup A] {t : Typ A} (h : t.Good) {G : Type} [Group G] (hG : Is hp K.rel h G) : Over rs G := by
  obtain ⟨y,_,f,H,⟨e⟩⟩ := hG
  have T := tri_of hp K.rel h fun ht => adm_ne hp K.rel h ht H
  have h5 := H.five T
  refine Over.iso e ⟨⟨h5,?_,?_⟩,?_⟩
  · rw [H.three,H.four]
    obtain ⟨p0,p1,p2⟩ := h.mid
    refine Subgroup.relIndex_eq_two_iff.mpr ⟨incHom f (.ofAdd p0),(inc_third f _ _).mpr p1,fun b hb => ?_⟩
    rw [eq_inc f hb.1,inc_inc,inc_fourth,inc_fourth,map_add,map_add,p1,p2]
    have hb2 : t.μ b.a = 0 := hb.2
    rw [hb2]
    generalize t.ν b.a = x
    revert x; decide
  · rw [H.four,Nat.card_eq_two_iff]
    refine ⟨1,⟨incHom f (.ofAdd t.z),(inc_fourth f _ _ _).mpr ⟨h.mz,h.nz⟩⟩,fun hh => ?_,?_⟩
    · exact h.z0 (congrArg (fun u : fourth f t.μ t.ν => u.1.a) hh).symm
    · refine Set.eq_univ_of_forall fun u => ?_
      rcases h.fix _ u.2.2.1 u.2.2.2 with q | q
      · left; exact Subtype.ext (Ext.ext q u.2.1)
      · right; exact Subtype.ext (Ext.ext q u.2.1)
  · have hr : (proj f).ker = radical h5 := (H.radical_eq (K.baseQ hp) T h5).symm
    exact ⟨_,hp.map_equiv ((QuotientGroup.quotientKerEquivOfSurjective (proj f) (proj_onto f)).symm.trans (QuotientGroup.quotientMulEquivOfEq hr))⟩

include K in
/-- Jede Gruppe der Ordnung 2048 über Q hat einen der drei Moduln. -/
theorem of_over {G : Type} [Group G] (hc : Nat.card G = 2048) (hG : Over rs G) : Is hp K.rel goodF G ∨ Is hp K.rel goodG G ∨ Is hp K.rel goodZ G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hc]; decide)
  obtain ⟨h,zs,hz⟩ := hG
  have hq : Nat.card (G ⧸ radical h.toFive) = 256 := by
    rw [← Nat.card_congr hz.indexEquiv,Nat.card_fin,K.len]; rfl
  have hr : Nat.card (radical h.toFive) = 8 := by
    have := (radical h.toFive).card_eq_card_quotient_mul_card_subgroup
    rw [hc,hq] at this; omega
  have hS := (K.series hp).1
  rcases split_radical h hr with ⟨i,hi⟩ | ⟨i,hi⟩ | ⟨i,hi⟩
  · exact .inl (exists_label hp K.rel goodF K.len hS h.toFive (hp.mulEquiv hz) i hi)
  · exact .inr (.inl (exists_label hp K.rel goodG K.len hS h.toFive (hp.mulEquiv hz) i hi))
  · exact .inr (.inr (exists_label hp K.rel goodZ K.len hS h.toFive (hp.mulEquiv hz) i hi))

include K in
/-- Verschiedene Moduln: fahnentreuer Vergleich. -/
theorem cross {A A' : Type} [AddCommGroup A] [AddCommGroup A'] {t : Typ A} {t' : Typ A'} (h : t.Good) (h' : t'.Good) {G G' : Type} [Group G] [Group G']
    (hG : Is hp K.rel h G) (hG' : Is hp K.rel h' G') (e : G ≃* G') : ∃ β : A ≃+ A', ∀ a, t.μ a = 0 ↔ t'.μ (β a) = 0 := by
  obtain ⟨y,_,f,H,⟨e1⟩⟩ := hG
  obtain ⟨y',_,f',H',⟨e2⟩⟩ := hG'
  obtain ⟨_,β,_,h1,_⟩ := adm_iso (K.baseQ hp) (tri_of hp K.rel h fun ht => adm_ne hp K.rel h ht H) (tri_of hp K.rel h' fun ht => adm_ne hp K.rel h' ht H') H H'
    ((e1.trans e).trans e2.symm)
  exact ⟨β,h1⟩

theorem not_FK (β : F8 ≃+ K8) : False := by
  have h1 : ∀ a : F8, a + a = 0 := by decide
  have h2 := h1 (β.symm (1,0))
  rw [← map_add] at h2
  have h3 := β.symm.injective (h2.trans (map_zero β.symm).symm)
  revert h3; decide

theorem not_GZ (β : K8 ≃+ K8) (h : ∀ a, tG.μ a = 0 ↔ tZ.μ (β a) = 0) : False := by
  have h1 : ∀ a : K8, tG.μ a = 0 → a + a = 0 := by decide
  have h2 := h1 (β.symm (1,0)) ((h _).mpr (by rw [β.apply_symm_apply]; decide))
  rw [← map_add] at h2
  have h3 := β.symm.injective (h2.trans (map_zero β.symm).symm)
  revert h3; decide

include K in
/-- Zählung über einem Kern: Summe über die Einträge der drei Moduln. -/
theorem kern_list (eF eG eZ : List Entry) (hF : ∀ E ∈ eF, E.Ok hp K.rel goodF) (hG : ∀ E ∈ eG, E.Ok hp K.rel goodG) (hZ : ∀ E ∈ eZ, E.Ok hp K.rel goodZ)
    (dF : apart eF = true) (dG : apart eG = true) (dZ : apart eZ = true) (cF : coverB true eF = true) (cG : coverB true eG = true) (cZ : coverB false eZ = true) {n : ℕ}
    (hn : (eF.map Entry.n).sum + ((eG.map Entry.n).sum + (eZ.map Entry.n).sum) = n) :
    ∃ l : List (Law 2048), l.length = n ∧ (∀ a ∈ l, Over rs (Carrier a)) ∧ l.Pairwise (fun a b => ¬ Nonempty (Carrier a ≃* Carrier b)) ∧
      ∀ a : Law 2048, Over rs (Carrier a) → ∃ b ∈ l, Nonempty (Carrier b ≃* Carrier a) := by
  have B := K.baseQ hp
  have hS := (K.series hp).1
  have c1 : Nat.card F8 = 8 := by simp [F8,Nat.card_eq_fintype_card]
  have c2 : Nat.card K8 = 8 := by simp [K8,Nat.card_eq_fintype_card]
  obtain ⟨l,l1,l2,l3,l4⟩ := part_list hp K.rel goodF B c1 K.len hS eF hF dF cF
  obtain ⟨k,k1,k2,k3,k4⟩ := part_list hp K.rel goodG B c2 K.len hS eG hG dG cG
  obtain ⟨j,j1,j2,j3,j4⟩ := part_list hp K.rel goodZ B c2 K.len hS eZ hZ dZ cZ
  refine ⟨l++(k++j),by rw [List.length_append,List.length_append,l1,k1,j1,hn],?_,?_,?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact over_of K hp goodF (l2 a ha)
    · rcases List.mem_append.mp ha with ha | ha
      · exact over_of K hp goodG (k2 a ha)
      · exact over_of K hp goodZ (j2 a ha)
  · refine List.pairwise_append.mpr ⟨l3,List.pairwise_append.mpr ⟨k3,j3,?_⟩,?_⟩
    · rintro a ha b hb ⟨e⟩
      obtain ⟨β,h⟩ := cross K hp goodG goodZ (k2 a ha) (j2 b hb) e
      exact not_GZ β h
    · rintro a ha b hb ⟨e⟩
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨β,_⟩ := cross K hp goodF goodG (l2 a ha) (k2 b hb) e; exact not_FK β
      · obtain ⟨β,_⟩ := cross K hp goodF goodZ (l2 a ha) (j2 b hb) e; exact not_FK β
  · intro a ha
    rcases of_over K hp (card_carrier a) ha with h | h | h
    · obtain ⟨b,hb,q⟩ := l4 _ h; exact ⟨b,List.mem_append_left _ hb,q⟩
    · obtain ⟨b,hb,q⟩ := k4 _ h; exact ⟨b,List.mem_append_right _ (List.mem_append_left _ hb),q⟩
    · obtain ⟨b,hb,q⟩ := j4 _ h; exact ⟨b,List.mem_append_right _ (List.mem_append_right _ hb),q⟩

theorem forall_nil {P : Entry → Prop} : ∀ E ∈ ([] : List Entry), P E := by simp
theorem forall_cons {P : Entry → Prop} {E : Entry} {l : List Entry} (h : P E) (hl : ∀ E ∈ l, P E) : ∀ E' ∈ E::l, P E' :=
  List.forall_mem_cons.mpr ⟨h,hl⟩

/-- Fassung als Kardinalzahl einer Menge von Isomorphietypen. -/
theorem card_types {P : (G : Type) → [Group G] → Prop} {n : ℕ} (h : ∃ l : List (Law 2048), l.length = n ∧ (∀ a ∈ l, P (Carrier a)) ∧
    l.Pairwise (fun a b => ¬ Nonempty (Carrier a ≃* Carrier b)) ∧ ∀ a : Law 2048, P (Carrier a) → ∃ b ∈ l, Nonempty (Carrier b ≃* Carrier a)) :
    Nat.card {τ : Types 2048 // ∃ a, isoType a = τ ∧ P (Carrier a)} = n := by
  classical
  obtain ⟨l,h1,h2,h3,h4⟩ := h
  have hnd : (l.map isoType).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact h3.imp fun {a b} hn he => hn ((isoType_eq_iff a b).mp he)
  have e : {τ : Types 2048 | ∃ a, isoType a = τ ∧ P (Carrier a)} = ((l.map isoType).toFinset : Set (Types 2048)) := by
    ext τ
    simp only [Set.mem_setOf_eq,List.coe_toFinset,List.mem_map]
    constructor
    · rintro ⟨a,rfl,ha⟩
      obtain ⟨b,hb,q⟩ := h4 a ha
      exact ⟨b,hb,(isoType_eq_iff b a).mpr q⟩
    · rintro ⟨a,ha,rfl⟩; exact ⟨a,rfl,h2 a ha⟩
  change Nat.card ({τ : Types 2048 | ∃ a, isoType a = τ ∧ P (Carrier a)} : Set _) = n
  rw [e,Nat.card_eq_card_toFinset]
  simp only [Finset.toFinset_coe]
  rw [List.toFinset_card_of_nodup hnd,List.length_map,h1]

end Gruppen2048.Fifth.Sym
