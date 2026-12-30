module

public import Gruppen2048.ChainCore

/-! # Die Gestalt der Frattinigruppe bei zyklischem Schwanz

`Tail G` fasst die Voraussetzungen zusammen: |P₂/P₃| = |P₃/P₄| = 2, die Reihe
endet, und die Quadratabbildung P₂/P₃ → P₃/P₄ ist nicht null.
-/

@[expose] public section

namespace Gruppen2048.Chain

open scoped commutatorElement
open LastPair ThirdSingle

variable {G : Type} [Group G]

theorem mul_mem_of_index {A B : Subgroup G} (h : B.relIndex A = 2) {u v : G}
    (hu : u ∈ A) (hv : v ∈ A) (hu' : u ∉ B) (hv' : v ∉ B) : u*v ∈ B := by
  have := Subgroup.mul_mem_iff_of_index_two (H := B.subgroupOf A) h (a := ⟨u,hu⟩) (b := ⟨v,hv⟩)
  simp only [Subgroup.mem_subgroupOf] at this
  exact this.mpr (by simp [hu',hv'])

structure Tail (G : Type) [Group G] : Prop where
  two : (series G 3).relIndex (series G 2) = 2
  three : (series G 4).relIndex (series G 3) = 2
  ends : ∃ c, series G c = ⊥
  square : ∃ a ∈ series G 2, a ^ 2 ∉ series G 4

theorem sq_mem {i : ℕ} {u : G} (hu : u ∈ series G i) : u ^ 2 ∈ series G (i+1) :=
  square_mem ⟨u,hu⟩

theorem br_mem {i : ℕ} {u : G} (hu : u ∈ series G i) (g : G) : ⁅u,g⁆ ∈ series G (i+1) :=
  bracket_mem ⟨u,hu⟩ g

theorem br_first {i : ℕ} {u w : G} (hu : u ∈ series G i) (hw : w ∈ series G 1) :
    ⁅u,w⁆ ∈ series G (i+2) := comm_first ⟨u,hu⟩ w hw

/-- (uv)² und u²v² unterscheiden sich um einen Kommutator. -/
theorem mul_sq_eq (u v : G) : (u*v)^2 = u^2 * (u⁻¹ * ⁅v,u⁆ * u) * v^2 := by
  simp [commutatorElement_def, sq, mul_assoc]

theorem mul_sq_mem {N : Subgroup G} [N.Normal] {u v : G} (hc : ⁅v,u⁆ ∈ N) :
    (u*v)^2 ∈ N ↔ u^2 * v^2 ∈ N := by
  have hd : (u*v^2)⁻¹ * ⁅v,u⁆ * (u*v^2) ∈ N := by
    have := (inferInstance : N.Normal).conj_mem _ hc (u*v^2)⁻¹
    rwa [inv_inv] at this
  have he : (u*v)^2 = (u^2*v^2) * ((u*v^2)⁻¹ * ⁅v,u⁆ * (u*v^2)) := by
    simp [commutatorElement_def, sq, mul_assoc]
  rw [he]
  exact N.mul_mem_cancel_right hd

variable (h : Tail G)
include h

theorem Tail.square_in {f : G} (hf : f ∈ series G 2) (hs : f ^ 2 ∈ series G 4) :
    f ∈ series G 3 := by
  by_contra hn
  obtain ⟨a,ha,hq⟩ := h.square
  have ha' : a ∉ series G 3 := fun hh => hq (sq_mem hh)
  have hm := mul_mem_of_index h.two hf ha hn ha'
  have h1 : (f*a)^2 ∈ series G 4 := sq_mem hm
  rw [mul_sq_mem (br_first ha (series_antitone (by decide : 1 ≤ 2) hf))] at h1
  exact hq (((series G 4).mul_mem_cancel_left hs).mp h1)

/-- Ein Element der Frattinigruppe mit Quadrat in P₃ hat alle Kommutatoren in P₃. -/
theorem Tail.br_third {p : G} (hp : p ∈ series G 1) (hs : p ^ 2 ∈ series G 3) (g : G) :
    ⁅p,g⁆ ∈ series G 3 := by
  have hf := br_mem hp g
  refine h.square_in hf ?_
  have h1 : ⁅p^2,g⁆ ∈ series G 4 := br_mem hs g
  have he : ⁅p^2,g⁆ = ⁅⁅p,g⁆,p⁆⁻¹ * ⁅p,g⁆^2 := by
    simp [commutatorElement_def, sq, mul_assoc]
  have h2 : ⁅⁅p,g⁆,p⁆ ∈ series G 4 := br_first hf hp
  rw [he] at h1
  exact ((series G 4).mul_mem_cancel_left (inv_mem h2)).mp h1

theorem Tail.exists_root : ∃ x : G, x ^ 4 ∉ series G 3 := by
  by_contra! hall
  have hp : ∀ p ∈ series G 1, p ^ 2 ∈ series G 3 := by
    intro p hp
    rw [series_one_eq] at hp
    induction hp using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨z,rfl⟩ := hy
      rw [← pow_mul]; exact hall z
    | one => rw [one_pow]; exact one_mem _
    | mul u v hu hv iu iv =>
      rw [← series_one_eq] at hu hv
      exact (mul_sq_mem (br_first hv hu)).mpr (mul_mem iu iv)
    | inv u _ iu => rw [inv_pow]; exact inv_mem iu
  have hle : series G 2 ≤ series G 3 :=
    (generated (i := 1) _).mpr ⟨fun u => hp u u.property,fun u g => h.br_third u.property (hp u u.property) g⟩
  have := h.two
  rw [Subgroup.relIndex_eq_one.mpr hle] at this
  exact absurd this (by decide)

/-- Die Quadrate aus P₂ erzeugen P₃. -/
theorem Tail.third_le {N : Subgroup G} [N.Normal] (hN : ∀ u ∈ series G 2, u ^ 2 ∈ N) :
    series G 3 ≤ N := by
  have step : ∀ i, series G (i+3) ≤ N ⊔ series G (i+4) := by
    intro i
    induction i with
    | zero =>
      obtain ⟨a,ha,hq⟩ := h.square
      intro u hu
      by_cases hu' : u ∈ series G 4
      · exact Subgroup.mem_sup_right hu'
      have hm := mul_mem_of_index h.three (sq_mem ha) hu hq hu'
      have : u = (a^2)⁻¹ * (a^2*u) := by group
      rw [this]
      exact mul_mem (inv_mem (Subgroup.mem_sup_left (hN a ha))) (Subgroup.mem_sup_right hm)
    | succ i ih =>
      refine (generated (i := i+3) _).mpr ⟨fun u => ?_,fun u g => ?_⟩
      · exact Subgroup.mem_sup_left (hN _ (series_antitone (by omega) u.property))
      · obtain ⟨n,hn,p,hp,he⟩ := Subgroup.mem_sup_of_normal_left.mp (ih u.property)
        rw [← he,commutatorElement_mul_left_eq_conj_mul]
        refine mul_mem ?_ (Subgroup.mem_sup_left ?_)
        · exact (inferInstance : (N ⊔ series G (i+5)).Normal).conj_mem _
            (Subgroup.mem_sup_right (br_mem hp g)) n
        · rw [commutatorElement_def,mul_assoc,mul_assoc,← mul_assoc g]
          exact mul_mem hn ((inferInstance : N.Normal).conj_mem _ (inv_mem hn) g)
  have all : ∀ j, series G 3 ≤ N ⊔ series G (j+3) := by
    intro j
    induction j with
    | zero => exact le_sup_right
    | succ j ih => exact ih.trans (sup_le le_sup_left (step j))
  obtain ⟨c,hc⟩ := h.ends
  have := all c
  rwa [series_stays (by omega : c ≤ c+3) hc,sup_bot_eq] at this

/-- P₂ ist zyklisch, erzeugt von x⁴. -/
theorem Tail.second_eq {x : G} (hx : x ^ 4 ∉ series G 3) :
    series G 2 = Subgroup.zpowers (x ^ 4) := by
  have hx2 : x ^ 4 ∈ series G 2 := pow_mem_series x 2
  have hz : Subgroup.zpowers (x^4) ≤ series G 2 := Subgroup.zpowers_le.mpr hx2
  have base : series G 2 ≤ Subgroup.zpowers (x^4) ⊔ series G 3 := by
    intro u hu
    by_cases hu' : u ∈ series G 3
    · exact Subgroup.mem_sup_right hu'
    have hm := mul_mem_of_index h.two hx2 hu hx hu'
    have : u = (x^4)⁻¹ * (x^4*u) := by group
    rw [this]
    exact mul_mem (inv_mem (Subgroup.mem_sup_left (Subgroup.mem_zpowers _))) (Subgroup.mem_sup_right hm)
  have all : ∀ j, series G 2 ≤ Subgroup.zpowers (x^4) ⊔ series G (j+3) := by
    intro j
    induction j with
    | zero => exact base
    | succ j ih =>
      -- Q = Normalteiler der Quadrate, geschnitten mit dem Ziel
      let Q := Subgroup.closure {y : G | ∃ u ∈ series G 2, y = u ^ 2}
      have hQ : Q.Normal := by
        refine Subgroup.Normal.mk fun n hn g => ?_
        induction hn using Subgroup.closure_induction with
        | mem y hy =>
          obtain ⟨u,hu,rfl⟩ := hy
          rw [← conj_pow]
          exact Subgroup.subset_closure
            ⟨_,(inferInstance : (series G 2).Normal).conj_mem u hu g,rfl⟩
        | one => simp
        | mul a b _ _ ha hb =>
          have : g*(a*b)*g⁻¹ = (g*a*g⁻¹)*(g*b*g⁻¹) := by group
          rw [this]; exact mul_mem ha hb
        | inv a _ ha =>
          have : g*a⁻¹*g⁻¹ = (g*a*g⁻¹)⁻¹ := by group
          rw [this]; exact inv_mem ha
      have hle : Q ≤ Subgroup.zpowers (x^4) ⊔ series G (j+4) := by
        refine (Subgroup.closure_le _).mpr ?_
        rintro _ ⟨u,hu,rfl⟩
        obtain ⟨z,hz',p,hp,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (ih hu)
        have hc : ⁅p,z⁆ ∈ series G (j+4) := series_antitone (by omega)
          (br_first hp (series_antitone (by decide : 1 ≤ 2) (hz hz')))
        rw [SetLike.mem_coe,mul_sq_eq]
        refine mul_mem (mul_mem (Subgroup.mem_sup_left (pow_mem hz' 2)) (Subgroup.mem_sup_right ?_))
          (Subgroup.mem_sup_right (sq_mem hp))
        simpa using (inferInstance : (series G (j+4)).Normal).conj_mem _ hc z⁻¹
      have h3 : series G 3 ≤ Q := h.third_le fun u hu => Subgroup.subset_closure ⟨u,hu,rfl⟩
      exact base.trans (sup_le le_sup_left (h3.trans hle))
  obtain ⟨c,hc⟩ := h.ends
  have := all c
  rw [series_stays (by omega : c ≤ c+3) hc,sup_bot_eq] at this
  exact le_antisymm this hz

theorem Tail.third_eq {x : G} (hx : x ^ 4 ∉ series G 3) :
    series G 3 = Subgroup.zpowers (x ^ 8) := by
  have h2 := h.second_eq hx
  apply le_antisymm
  · have hn : (Subgroup.zpowers (x^8)).Normal := by
      refine Subgroup.Normal.mk fun n hn g => ?_
      obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
      have hm := (inferInstance : (series G 2).Normal).conj_mem _ (pow_mem_series x 2) g
      change g * x^4 * g⁻¹ ∈ _ at hm
      rw [h2] at hm
      obtain ⟨r,hr⟩ := Subgroup.mem_zpowers_iff.mp hm
      refine Subgroup.mem_zpowers_iff.mpr ⟨r*k,?_⟩
      have : x^8 = (x^4)^2 := by rw [← pow_mul]
      rw [← conj_zpow,this,← conj_pow,← hr]
      simp only [← zpow_natCast,← zpow_mul]
      congr 1; ring
    apply h.third_le
    intro u hu
    rw [h2] at hu
    obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
    refine Subgroup.mem_zpowers_iff.mpr ⟨k,?_⟩
    simp only [← zpow_natCast,← zpow_mul]
    congr 1; push_cast; ring
  · exact Subgroup.zpowers_le.mpr (pow_mem_series x 3)

/-- Der Hauptsatz: x² und die Elemente vom Quadrat eins erzeugen P₁; diese
Elemente vertauschen mit P₁ und haben mit jedem g einen Kommutator vom Quadrat
eins in P₂, der mit g vertauscht. -/
theorem Tail.involution {n : G} (hn : n ∈ series G 1) (hs : n ^ 2 = 1) (g : G) :
    ⁅n,g⁆ ∈ series G 3 ∧ ⁅n,g⁆ ^ 2 = 1 ∧ Commute ⁅n,g⁆ g ∧ Commute n (g^2) := by
  obtain ⟨x,hx⟩ := h.exists_root
  obtain ⟨c,hc⟩ := h.ends
  have hx1 : x ^ 2 ^ c = 1 := by
    have := pow_mem_series x c
    rwa [hc,Subgroup.mem_bot] at this
  have h3 := h.third_eq hx
  have hb : ∀ g, ⁅n,g⁆ ∈ series G 3 := h.br_third hn (by rw [hs]; exact one_mem _)
  have hbx := hb x
  rw [h3] at hbx
  have hsq := bracket_root_sq hx1 (by rw [hs]; exact Commute.one_left _) hbx
  have hcx := commute_square hbx hsq
  have hN : (Subgroup.zpowers (x^8)).Normal := by rw [← h3]; infer_instance
  have hc8 : Commute n (x^8) := by
    have : x^8 = (x^2)^4 := by rw [← pow_mul]
    rw [this]; exact hcx.pow_right 4
  have hbg := hb g
  rw [h3] at hbg
  exact ⟨hb g,Chain.involution hN hs hc8 hbg⟩

theorem Tail.involution_central {n p : G} (hn : n ∈ series G 1) (hs : n ^ 2 = 1)
    (hp : p ∈ series G 1) : Commute n p := by
  have hle : series G 1 ≤ Subgroup.centralizer ({n} : Set G) := by
    rw [series_one_eq]
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨y,rfl⟩
    exact Subgroup.mem_centralizer_singleton_iff.mpr (h.involution hn hs y).2.2.2.eq.symm
  exact (Subgroup.mem_centralizer_singleton_iff.mp (hle hp)).symm

/-- Jedes Element der Frattinigruppe ist ein Element vom Quadrat eins mal eine Potenz von x². -/
theorem Tail.split {x : G} (hx : x ^ 4 ∉ series G 3) {p : G} (hp : p ∈ series G 1) :
    ∃ n ∈ series G 1, ∃ k : ℤ, n ^ 2 = 1 ∧ p = n * (x^2)^k := by
  have hx1 : x^2 ∈ series G 1 := pow_mem_series x 1
  have h3 := h.third_eq hx
  obtain ⟨c,hc⟩ := h.ends
  have hxc : x ^ 2 ^ c = 1 := by
    have := pow_mem_series x c
    rwa [hc,Subgroup.mem_bot] at this
  have key : ∀ q ∈ series G 1, q^2 ∈ series G 3 →
      ∃ n ∈ series G 1, ∃ k : ℤ, n ^ 2 = 1 ∧ q = n * (x^2)^k := by
    intro q hq hs
    have hb := h.br_third hq hs x
    rw [h3] at hb hs
    obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp hs
    have hcq : Commute (q^2) x := by
      rw [← hj]; exact ((Commute.refl x).pow_left 8).zpow_left j
    have hcx := commute_square hb (bracket_root_sq hxc hcq hb)
    refine ⟨q*(x^2)^(-2*j),mul_mem hq (zpow_mem hx1 _),2*j,?_,?_⟩
    · rw [(hcx.zpow_right _).mul_pow,← hj]
      simp only [← zpow_natCast,← zpow_mul,← zpow_add]
      convert zpow_zero x using 2
      push_cast; ring
    · rw [mul_assoc,← zpow_add]
      have : -2*j+2*j = 0 := by ring
      rw [this,zpow_zero,mul_one]
  by_cases hs : p^2 ∈ series G 3
  · exact key p hp hs
  have h4 : (x^2)^2 ∉ series G 3 := by rwa [← pow_mul]
  have hm : (p*x^2)^2 ∈ series G 3 := by
    rw [mul_sq_mem (br_first hx1 hp)]
    exact mul_mem_of_index h.two (sq_mem hp) (sq_mem hx1) hs h4
  obtain ⟨n,hn,k,hn2,he⟩ := key _ (mul_mem hp hx1) hm
  refine ⟨n,hn,k-1,hn2,?_⟩
  rw [zpow_sub_one,← mul_assoc,← he,mul_inv_cancel_right]

/-- Die Frattinigruppe ist abelsch. -/
theorem Tail.commutative {p q : G} (hp : p ∈ series G 1) (hq : q ∈ series G 1) : Commute p q := by
  obtain ⟨x,hx⟩ := h.exists_root
  obtain ⟨n,hn,k,hs,rfl⟩ := h.split hx hp
  obtain ⟨m,hm,l,ht,rfl⟩ := h.split hx hq
  have hx1 : x^2 ∈ series G 1 := pow_mem_series x 1
  have hr := h.involution_central hn hs (mul_mem hm (zpow_mem hx1 l))
  have h2 : Commute ((x^2)^k) (m*(x^2)^l) :=
    ((h.involution_central hm ht (zpow_mem hx1 k)).symm).mul_right
      ((Commute.refl _).zpow_zpow k l)
  exact hr.mul_left h2

end Gruppen2048.Chain
