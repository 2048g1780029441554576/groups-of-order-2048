module

public import Gruppen2048.FifthTrans

/-! Der Radikalteil der Ordnung acht ist einer der drei Moduln, samt Fahne. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth.Sym

open PC Ext Descent State LastPair ThirdSingle Chain
open scoped commutatorElement

structure Steps {N : Type} [CommGroup N] (P3 P4 : Subgroup N) (n p z : N) : Prop where
  le : P4 ≤ P3
  z4 : z ∈ P4
  z1 : z ≠ 1
  zz : ∀ w ∈ P4, w = 1 ∨ w = z
  p3 : p ∈ P3
  p4 : p ∉ P4
  pp : ∀ w ∈ P3, w ∈ P4 ∨ w*p⁻¹ ∈ P4
  n3 : n ∉ P3
  nn : ∀ w, w ∈ P3 ∨ w*n⁻¹ ∈ P3

variable {N : Type} [CommGroup N] {P3 P4 : Subgroup N} {n p z : N} {A : Type} [AddCommGroup A]

theorem Steps.build (S : Steps P3 P4 n p z) {t : Typ A} (h : t.Core) (i : A →+ Additive N) {n0 p0 : A} (n1 : t.μ n0 = 1) (n2 : t.ν n0 = 0)
    (p1 : t.μ p0 = 0) (p2 : t.ν p0 = 1) (hn : (i n0).toMul = n) (hp : (i p0).toMul = p) (hz : (i t.z).toMul = z) :
    ∃ j : Multiplicative A ≃* N, ∀ a, (j (.ofAdd a) ∈ P3 ↔ t.μ a = 0) ∧ (j (.ofAdd a) ∈ P4 ↔ t.μ a = 0 ∧ t.ν a = 0) := by
  let k (a : A) : N := (i a).toMul
  have ka (a b : A) : k (a+b) = k a * k b := by change (i (a+b)).toMul = _; rw [map_add]; rfl
  have k0 : k 0 = 1 := by change (i 0).toMul = _; rw [map_zero]; rfl
  have low (a : A) (h1 : t.μ a = 0) (h2 : t.ν a = 0) : k a ∈ P4 := by
    rcases h.fix a h1 h2 with rfl | rfl
    · rw [k0]; exact one_mem _
    · change (i t.z).toMul ∈ _; rw [hz]; exact S.z4
  have back (a b : A) : k a = k (a-b) * k b := by rw [← ka,sub_add_cancel]
  have mid (a : A) (h1 : t.μ a = 0) (h2 : t.ν a = 1) : k a ∈ P3 ∧ k a ∉ P4 := by
    have h3 := low (a-p0) (by rw [map_sub,h1,p1,sub_self]) (by rw [map_sub,h2,p2,sub_self])
    have hk : k p0 = p := hp
    rw [back a p0,hk]
    exact ⟨mul_mem (S.le h3) S.p3,fun h4 => S.p4 ((P4.mul_mem_cancel_left h3).mp h4)⟩
  have m3 (a : A) (h1 : t.μ a = 0) : k a ∈ P3 := by
    rcases z2 (t.ν a) with h2 | h2
    · exact S.le (low a h1 h2)
    · exact (mid a h1 h2).1
  have top (a : A) (h1 : t.μ a = 1) : k a ∉ P3 := by
    have h3 := m3 (a-n0) (by rw [map_sub,h1,n1,sub_self])
    have hk : k n0 = n := hn
    rw [back a n0,hk]
    exact fun h4 => S.n3 ((P3.mul_mem_cancel_left h3).mp h4)
  have e3 (a : A) : k a ∈ P3 ↔ t.μ a = 0 := ⟨fun h1 => (z2 _).resolve_right fun h2 => top a h2 h1,m3 a⟩
  have e4 (a : A) : k a ∈ P4 ↔ t.μ a = 0 ∧ t.ν a = 0 := by
    constructor
    · intro h1
      have h2 := (e3 a).mp (S.le h1)
      exact ⟨h2,(z2 _).resolve_right fun h3 => (mid a h2 h3).2 h1⟩
    · exact fun h1 => low a h1.1 h1.2
  let j0 : Multiplicative A →* N := { toFun a := k a.toAdd, map_one' := k0, map_mul' a b := ka _ _ }
  have inj : Function.Injective j0 := (injective_iff_map_eq_one _).mpr fun a ha => by
    have ha : k a.toAdd = 1 := ha
    have h1 := (e4 a.toAdd).mp (by rw [ha]; exact one_mem _)
    rcases h.fix _ h1.1 h1.2 with h2 | h2
    · exact h2
    · rw [h2] at ha; exact absurd (hz.symm.trans ha) S.z1
  have s4 (w : N) (hw : w ∈ P4) : ∃ a, k a = w := by
    rcases S.zz w hw with rfl | rfl
    · exact ⟨0,k0⟩
    · exact ⟨t.z,hz⟩
  have s3 (w : N) (hw : w ∈ P3) : ∃ a, k a = w := by
    rcases S.pp w hw with h1 | h1
    · exact s4 w h1
    · obtain ⟨a,ha⟩ := s4 _ h1
      exact ⟨a+p0,by rw [ka,ha,show k p0 = p from hp,inv_mul_cancel_right]⟩
  have sur : Function.Surjective j0 := fun w => by
    rcases S.nn w with h1 | h1
    · obtain ⟨a,ha⟩ := s3 w h1; exact ⟨.ofAdd a,ha⟩
    · obtain ⟨a,ha⟩ := s3 _ h1
      exact ⟨.ofAdd (a+n0),by change k (a+n0) = w; rw [ka,ha,show k n0 = n from hn,inv_mul_cancel_right]⟩
  exact ⟨MulEquiv.ofBijective j0 ⟨inj,sur⟩,fun a => ⟨e3 a,e4 a⟩⟩

/-- Hom aus ℤ/m mit 1 ↦ g. -/
theorem zhom {B : Type} [AddCommGroup B] (m : ℕ) (g : B) (h : m • g = 0) : ∃ i : ZMod m →+ B, i 1 = g := by
  let f : ℤ →+ B := zmultiplesHom B g
  refine ⟨ZMod.lift m ⟨f,by simpa [f] using h⟩,?_⟩
  have := ZMod.lift_coe m (⟨f,by simpa [f] using h⟩ : {f : ℤ →+ B // f m = 0}) 1
  simpa [f] using this

/-- Fahnentreu zu einem der Moduln. -/
def Fl (P3 P4 : Subgroup N) (t : Typ A) : Prop :=
  ∃ j : Multiplicative A ≃* N, ∀ a, (j (.ofAdd a) ∈ P3 ↔ t.μ a = 0) ∧ (j (.ofAdd a) ∈ P4 ↔ t.μ a = 0 ∧ t.ν a = 0)

theorem Steps.split (S : Steps P3 P4 n p z) (sq : ∀ w, w*w ∈ P4) : Fl P3 P4 tF ∨ Fl P3 P4 tG ∨ Fl P3 P4 tZ := by
  have hz2 : z*z = 1 := (S.zz _ (sq z)).resolve_right fun h => S.z1 (mul_eq_left.mp h)
  have two {w : N} (h : w*w = 1) : (2 : ℕ) • (Additive.ofMul w) = 0 := by rw [two_nsmul]; exact h
  have four {w : N} (h : w*w = z) : (4 : ℕ) • (Additive.ofMul w) = 0 := by
    rw [show 4 = 2*2 from rfl,mul_nsmul,two_nsmul,two_nsmul]
    change w*w*(w*w) = 1; rw [h,hz2]
  have dbl {w : N} {i : ZMod 4 →+ Additive N} (hi : i 1 = .ofMul w) (h : w*w = z) : i 2 = .ofMul z := by
    rw [show (2 : ZMod 4) = 1+1 by decide,map_add,hi]; exact h
  by_cases hp : p*p = 1
  · by_cases hn : n*n = 1
    · left
      obtain ⟨iz,hz⟩ := zhom 2 (Additive.ofMul z) (two hz2)
      obtain ⟨ip,hp⟩ := zhom 2 (Additive.ofMul p) (two hp)
      obtain ⟨i_n,hn⟩ := zhom 2 (Additive.ofMul n) (two hn)
      refine S.build coreF (iz.coprod (ip.coprod i_n)) (n0 := (0,0,1)) (p0 := (0,1,0)) (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ <;>
        simp [tF,hz,hp,hn]
    · right; left
      have hn := (S.zz _ (sq n)).resolve_left hn
      obtain ⟨ip,hp⟩ := zhom 2 (Additive.ofMul p) (two hp)
      obtain ⟨i_n,h1⟩ := zhom 4 (Additive.ofMul n) (four hn)
      refine S.build coreG (i_n.coprod ip) (n0 := (1,0)) (p0 := (0,1)) (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_
      · simp [h1]
      · simp [hp]
      · change ((i_n.coprod ip) (2,0)).toMul = z
        rw [AddMonoidHom.coprod_apply,map_zero,add_zero,dbl h1 hn]; rfl
  · right; right
    have hp := (S.zz _ (sq p)).resolve_left hp
    -- n durch np ersetzen, falls n² = z
    obtain ⟨m,hm,hm2⟩ : ∃ m, Steps P3 P4 m p z ∧ m*m = 1 := by
      by_cases hn : n*n = 1
      · exact ⟨n,S,hn⟩
      · have hn := (S.zz _ (sq n)).resolve_left hn
        refine ⟨n*p,{ S with n3 := fun h => S.n3 ((P3.mul_mem_cancel_right S.p3).mp h), nn := fun w => ?_ },?_⟩
        · refine (S.nn w).imp_right fun h => ?_
          rw [mul_inv,← mul_assoc]; exact mul_mem h (inv_mem S.p3)
        · rw [mul_mul_mul_comm,hn,hp,hz2]
    obtain ⟨i_n,hn⟩ := zhom 2 (Additive.ofMul m) (two hm2)
    obtain ⟨ip,h1⟩ := zhom 4 (Additive.ofMul p) (four hp)
    refine hm.build coreZ (ip.coprod i_n) (n0 := (0,1)) (p0 := (1,0)) (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_
    · simp [hn]
    · simp [h1]
    · change ((ip.coprod i_n) (2,0)).toMul = z
      rw [AddMonoidHom.coprod_apply,map_zero,add_zero,dbl h1 hp]; rfl

variable {G : Type} [Group G]

theorem index_two {P R : Subgroup G} (h : P.relIndex R = 2) : ∃ a ∈ R, a ∉ P ∧ ∀ w ∈ R, w ∈ P ∨ w*a⁻¹ ∈ P := by
  obtain ⟨a,ha⟩ : ∃ a ∈ R, a ∉ P := by
    by_contra hn
    push Not at hn
    have : P.relIndex R = 1 := Subgroup.relIndex_eq_one.mpr hn
    omega
  refine ⟨a,ha.1,ha.2,fun w hw => ?_⟩
  by_cases h1 : w ∈ P
  · exact .inl h1
  · exact .inr (mul_mem_of_index h hw (inv_mem ha.1) h1 fun h2 => ha.2 (inv_mem_iff.mp h2))

/-- Ist N₀ von der Ordnung acht, so ist es fahnentreu einer der drei Moduln. -/
theorem split_radical [Finite G] (h : Pair G) (hc : Nat.card (radical h.toFive) = 8) :
    (∃ i, Flagged tF (radical h.toFive) i) ∨ (∃ i, Flagged tG (radical h.toFive) i) ∨ ∃ i, Flagged tZ (radical h.toFive) i := by
  set R := radical h.toFive with hR
  have c4 := h.four
  have c43 : series G 4 ≤ series G 3 := series_antitone (by decide)
  have c3R : series G 3 ≤ R := third_le_radical h.toFive
  have c3 : Nat.card (series G 3) = 4 := by
    have := Subgroup.relIndex_mul_card (series G 4) (series G 3)
    rw [inf_eq_left.mpr c43,h.three,c4] at this; exact this.symm
  have i3 : (series G 3).relIndex R = 2 := by
    have := Subgroup.relIndex_mul_card (series G 3) R
    rw [inf_eq_left.mpr c3R,c3,hc] at this; omega
  obtain ⟨n,n1,n2,n3⟩ := index_two i3
  obtain ⟨p,p1,p2,p3⟩ := index_two h.three
  obtain ⟨z,z1,z2,z3⟩ : ∃ z ∈ series G 4, z ≠ 1 ∧ ∀ w ∈ series G 4, w = 1 ∨ w = z := by
    obtain ⟨u,v,huv,hu⟩ := Nat.card_eq_two_iff.mp c4
    have hall (w : series G 4) : w = u ∨ w = v := by have : w ∈ ({u,v} : Set _) := by rw [hu]; trivial
                                                     simpa using this
    rcases hall 1 with h1 | h1
    · exact ⟨v,v.2,fun h2 => huv (h1.symm.trans (Subtype.ext h2.symm)),fun w hw => (hall ⟨w,hw⟩).imp (fun h3 => congrArg Subtype.val (h3.trans h1.symm)) (congrArg Subtype.val)⟩
    · exact ⟨u,u.2,fun h2 => huv ((Subtype.ext h2 : u = 1).trans h1),fun w hw => ((hall ⟨w,hw⟩).symm).imp (fun h3 => congrArg Subtype.val (h3.trans h1.symm)) (congrArg Subtype.val)⟩
  letI : CommGroup R := { (inferInstance : Group R) with mul_comm := fun a b => Subtype.ext (radical_commute h.toFive a.2 b.2).eq }
  have S : Steps ((series G 3).subgroupOf R) ((series G 4).subgroupOf R) (⟨n,n1⟩ : R) ⟨p,c3R p1⟩ ⟨z,c3R (c43 z1)⟩ := {
    le := fun w hw => c43 hw
    z4 := z1
    z1 := fun h1 => z2 (congrArg Subtype.val h1)
    zz := fun w hw => (z3 w.1 hw).imp (fun h1 => Subtype.ext h1) fun h1 => Subtype.ext h1
    p3 := p1
    p4 := p2
    pp := fun w hw => p3 w.1 hw
    n3 := n2
    nn := fun w => n3 w.1 w.2 }
  have key {A : Type} [AddCommGroup A] (t : Typ A) (hf : Fl ((series G 3).subgroupOf R) ((series G 4).subgroupOf R) t) : ∃ i, Flagged t R i := by
    obtain ⟨j,hj⟩ := hf; exact ⟨j,fun a => (hj a).1,fun a => (hj a).2⟩
  exact (S.split fun w => by have := w.2.2.1; rwa [pow_two] at this).imp (key tF) (Or.imp (key tG) (key tZ))

end Gruppen2048.Fifth.Sym
