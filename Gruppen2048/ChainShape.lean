module

public import Gruppen2048.ChainTail

/-! # Die Reihe der Modelle

`Datum.Proper` ist die Spannbedingung, unter der die Frattinigruppe des Modells
genau {v = 0} ist. Auch sie enthält h nicht. `shape_of` und `proper_of` zeigen:
Abgeschlossene, echte Daten liefern genau die Gruppen in Fall I.
-/

@[expose] public section

namespace Gruppen2048.Chain

open Gruppen2048.Binary (Vec)
open Model (low high)
open scoped commutatorElement

variable {d k h : ℕ}

/-- Diagonale des Datums in der zweiten Schicht. -/
def Datum.diag (D : Datum (Vec d) (Vec k)) (v : Vec d) : F2 × Vec k :=
  ((D.root v + D.sign v) * D.root v,D.form v v)

def Datum.Proper (D : Datum (Vec d) (Vec k)) : Prop :=
  AddSubgroup.closure (Set.range D.diag) = ⊤

/-- Die Reihe in einem zyklischen Glied, auf dem die Gruppe durch Vorzeichen wirkt. -/
theorem series_next {G : Type} [Group G] {i : ℕ} {u : G} (hu : series G i = Subgroup.zpowers u)
    (hc : ∀ g, g*u*g⁻¹ = u ∨ g*u*g⁻¹ = u⁻¹) : series G (i+1) = Subgroup.zpowers (u^2) := by
  apply le_antisymm
  · rw [series_succ]
    refine sup_le ((Subgroup.closure_le _).mpr ?_) (Subgroup.commutator_le.mpr ?_)
    · rintro _ ⟨x,hx,rfl⟩
      change x ∈ series G i at hx
      rw [hu] at hx
      obtain ⟨n,rfl⟩ := hx
      exact ⟨n,by change (u^2)^n = (u^n)^2; rw [← zpow_natCast,← zpow_natCast,← zpow_mul,← zpow_mul,mul_comm]⟩
    · intro x hx g _
      rw [hu] at hx
      obtain ⟨n,rfl⟩ := hx
      change ⁅u^n,g⁆ ∈ _
      have h1 : ⁅u^n,g⁆ = u^n * (g*u*g⁻¹)^(-n) := by
        rw [conj_zpow,commutatorElement_def,zpow_neg]; group
      rw [h1]
      rcases hc g with h2 | h2
      · rw [h2,← zpow_add,add_neg_cancel,zpow_zero]; exact one_mem _
      · refine ⟨n,?_⟩
        change (u^2)^n = _
        rw [h2,inv_zpow,zpow_neg,inv_inv,← zpow_natCast,← zpow_mul,← zpow_add]
        congr 1; push_cast; ring
  · exact Subgroup.zpowers_le.mpr (sq_mem (by rw [hu]; exact Subgroup.mem_zpowers u))

section Image

variable {G : Type} [Group G] {D : Datum (Vec d) (Vec k)}

/-- Der Kern als Untergruppe von G. -/
def flatHom (hD : D.Closed) (F : Model D h ≃* G) :
    Multiplicative (ZMod (2^(h+3)) × Vec k) →* G :=
  MonoidHom.mk' (fun a => F ⟨a.toAdd.1,a.toAdd.2,0⟩) (by
    intro a b
    rw [← map_mul F,Extract.flat_mul hD]; rfl)

def classHom (F : Model D h ≃* G) : G →* Multiplicative (Vec d) :=
  MonoidHom.mk' (fun g => Multiplicative.ofAdd (F.symm g).v) (by
    intro a b; rw [map_mul]; rfl)

theorem flat_zpow (hD : D.Closed) (F : Model D h ≃* G) (n : ℤ) :
    (F ⟨1,0,0⟩)^n = F ⟨((n : ℤ) : ZMod (2^(h+3))),0,0⟩ := by
  have h1 := map_zpow (flatHom hD F) (Multiplicative.ofAdd (1,0)) n
  have h2 : (Multiplicative.ofAdd ((1 : ZMod (2^(h+3))),(0 : Vec k)))^n =
      Multiplicative.ofAdd ((n : ZMod (2^(h+3))),(0 : Vec k)) := by
    change Multiplicative.ofAdd (n • ((1 : ZMod (2^(h+3))),(0 : Vec k))) = _
    congr 1
    ext1 <;> simp
  rw [h2] at h1
  exact h1.symm

theorem flat_conj (hD : D.Closed) (F : Model D h ≃* G) (g : G) (a : ZMod (2^(h+3))) (w : Vec k) :
    let v := (F.symm g).v
    g * F ⟨a,w,0⟩ * g⁻¹ = F ⟨(D.eps v : ZMod (2^(h+3))) * a + high h (D.tau v * low h a + D.act v w),w,0⟩ := by
  intro v
  rw [mul_inv_eq_iff_eq_mul]
  obtain ⟨y,rfl⟩ := F.surjective g
  have hv : v = y.v := by change (F.symm (F y)).v = _; rw [F.symm_apply_apply]
  rw [hv,← map_mul,← map_mul]
  congr 1
  have h1 : y = ⟨y.a,y.k,0⟩ * ⟨0,0,y.v⟩ := by rw [Extract.flat_mul hD]; simp
  conv_lhs => rw [h1,Model.mul_assoc' hD,Extract.act_right hD,Extract.flat_mul hD]
  rw [Extract.flat_mul hD]
  exact Model.ext (add_comm _ _) (add_comm _ _) rfl

theorem flat_square (hD : D.Closed) (F : Model D h ≃* G) (g : G) :
    ∃ a w, g^2 = F ⟨a,w,0⟩ ∧ (low h a,w) = D.diag (F.symm g).v := by
  obtain ⟨y,rfl⟩ := F.surjective g
  rw [F.symm_apply_apply]
  refine ⟨(y*y).a,(y*y).k,?_,?_⟩
  · rw [sq,← map_mul]
    congr 1
    exact Model.ext rfl rfl (vec_twice y.v)
  · rw [Model.low_mul,Model.mul_k,CharTwo.add_self_eq_zero,vec_twice,zero_add,zero_add]; rfl

theorem one_model (hD : D.Closed) (F : Model D h ≃* G) : F ⟨0,0,0⟩ = 1 := map_one (flatHom hD F)

theorem order_root (hD : D.Closed) (F : Model D h ≃* G) : orderOf (F ⟨1,0,0⟩) = 2^(h+3) := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    rw [← zpow_natCast,flat_zpow hD F,Int.cast_natCast,ZMod.natCast_self,one_model hD F]
  · have h1 := pow_orderOf_eq_one (F ⟨1,0,0⟩)
    rw [← zpow_natCast,flat_zpow hD F,← one_model hD F] at h1
    have h2 := congrArg Model.a (F.injective h1)
    change (((orderOf (F ⟨1,0,0⟩) : ℕ) : ℤ) : ZMod (2^(h+3))) = 0 at h2
    rw [Int.cast_natCast] at h2
    exact (ZMod.natCast_eq_zero_iff _ _).mp h2

/-- Erhält der Isomorphismus die Frattinigruppe, so ist das Datum echt. -/
theorem proper_of (hD : D.Closed) (F : Model D h ≃* G)
    (hF : ∀ x, F x ∈ series G 1 ↔ x.v = 0) : D.Proper := by
  rw [Datum.Proper,AddSubgroup.eq_top_iff']
  rintro ⟨x,w⟩
  let C := AddSubgroup.closure (Set.range D.diag)
  let L : ZMod (2^(h+3)) × Vec k →+ F2 × Vec k :=
    (low h).toAddMonoidHom.prodMap (AddMonoidHom.id _)
  let S : Subgroup G := (AddSubgroup.toSubgroup (C.comap L)).map (flatHom hD F)
  have h1 : series G 1 ≤ S := by
    rw [series_one_eq]
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨g,rfl⟩
    obtain ⟨a,y,h2,h3⟩ := flat_square hD F g
    refine ⟨Multiplicative.ofAdd (a,y),?_,h2.symm⟩
    change (low h a,y) ∈ C
    rw [h3]; exact AddSubgroup.subset_closure ⟨_,rfl⟩
  have h2 : F ⟨((up x : ℤ) : ZMod (2^(h+3))),w,0⟩ ∈ S := h1 ((hF _).mpr rfl)
  obtain ⟨y,hy,h3⟩ := h2
  have h4 := F.injective h3
  have h5 : y.toAdd = (((up x : ℤ) : ZMod (2^(h+3))),w) :=
    Prod.ext (congrArg Model.a h4) (congrArg Model.k h4)
  have h6 : L y.toAdd ∈ C := hy
  rw [h5] at h6
  have h7 : L (((up x : ℤ) : ZMod (2^(h+3))),w) = (x,w) := by
    change (low h ((up x : ℤ) : ZMod (2^(h+3))),w) = _
    rw [Extract.low_cast,up_cast]
  rwa [h7] at h6

theorem unit_of_low {b : ZMod (2^(h+3))} (hb : low h b = 1) : IsUnit b := by
  obtain ⟨n,rfl⟩ := ZMod.intCast_surjective b
  rw [Extract.low_cast] at hb
  rw [ZMod.isUnit_intCast_iff_isCoprime]
  have ho : ¬ (2:ℤ) ∣ n := by
    rintro ⟨c,hc⟩
    rw [hc,Int.cast_mul,show ((2:ℤ) : F2) = 0 by decide,zero_mul] at hb
    exact absurd hb (by decide)
  have : n = 2*(n/2)+1 := by omega
  push_cast
  exact IsCoprime.pow_left ⟨-(n/2),1,by linear_combination this⟩

/-- Für echte Daten ist {v = 0} die Frattinigruppe. -/
theorem first_of (hD : D.Closed) (hP : D.Proper) (F : Model D h ≃* G) (x : Model D h) :
    F x ∈ series G 1 ↔ x.v = 0 := by
  constructor
  · intro hx
    have h1 : series G 1 ≤ (classHom F).ker := by
      rw [series_one_eq]
      refine (Subgroup.closure_le _).mpr ?_
      rintro _ ⟨g,rfl⟩
      change classHom F (g^2) = 1
      rw [map_pow]; exact Binary.vector_sq _
    have h2 : (F.symm (F x)).v = 0 := h1 hx
    rwa [F.symm_apply_apply] at h2
  · intro hx
    let S : AddSubgroup (ZMod (2^(h+3)) × Vec k) :=
      Subgroup.toAddSubgroup' ((series G 1).comap (flatHom hD F))
    let L : ZMod (2^(h+3)) × Vec k →+ F2 × Vec k :=
      (low h).toAddMonoidHom.prodMap (AddMonoidHom.id _)
    have hS : ∀ a w, (a,w) ∈ S ↔ F ⟨a,w,0⟩ ∈ series G 1 := fun _ _ => Iff.rfl
    have hL : S.map L = ⊤ := by
      rw [eq_top_iff,← hP,AddSubgroup.closure_le]
      rintro _ ⟨v,rfl⟩
      obtain ⟨a,w,h2,h3⟩ := flat_square hD F (F ⟨0,0,v⟩)
      rw [F.symm_apply_apply] at h3
      exact ⟨(a,w),(hS _ _).mpr (by rw [← h2]; exact pow_mem_series _ 1),h3⟩
    have hL' : ∀ y, ∃ s ∈ S, L s = y := fun y => by
      have : y ∈ S.map L := by rw [hL]; trivial
      exact this
    obtain ⟨⟨b,w⟩,hb,hb'⟩ := hL' (1,0)
    have hb1 : low h b = 1 := congrArg Prod.fst hb'
    obtain ⟨u,rfl⟩ := unit_of_low hb1
    have hdouble : ∀ c, (c+c,(0 : Vec k)) ∈ S := by
      intro c
      obtain ⟨n,hn⟩ := ZMod.intCast_surjective (c * ((u⁻¹ : (ZMod (2^(h+3)))ˣ) : ZMod (2^(h+3))))
      have h1 := S.zsmul_mem (S.add_mem hb hb) n
      convert h1 using 1
      refine Prod.ext ?_ ?_
      · change c + c = n • ((u : ZMod (2^(h+3))) + u)
        rw [zsmul_eq_mul,hn,mul_add,mul_assoc,Units.inv_mul,mul_one]
      · change (0 : Vec k) = n • (w+w)
        rw [vec_twice,smul_zero]
    obtain ⟨⟨a,y⟩,hs,hs'⟩ := hL' (L (x.a,x.k))
    have h1 : low h (x.a - a) = 0 := by
      have : low h a = low h x.a := congrArg Prod.fst hs'
      rw [map_sub,this,sub_self]
    have h2 : y = x.k := congrArg Prod.snd hs'
    obtain ⟨c,hc⟩ := Extract.double_of_low h1
    have h3 := S.add_mem (hdouble c) hs
    have h4 : ((c+c,(0 : Vec k)) + (a,y)) = (x.a,x.k) := by
      refine Prod.ext ?_ ?_
      · change c + c + a = x.a; rw [← hc]; ring
      · change 0 + y = x.k; rw [zero_add,h2]
    rw [h4,hS] at h3
    have h5 : x = ⟨x.a,x.k,0⟩ := Model.ext rfl rfl hx
    rw [h5]; exact h3

theorem second_of (hD : D.Closed) (hP : D.Proper) (F : Model D h ≃* G) :
    series G 2 = Subgroup.zpowers ((F ⟨1,0,0⟩)^2) := by
  have hdouble : ∀ a : ZMod (2^(h+3)), low h a = 0 → F ⟨a,0,0⟩ ∈ Subgroup.zpowers ((F ⟨1,0,0⟩)^2) := by
    intro a ha
    obtain ⟨c,rfl⟩ := Extract.double_of_low ha
    obtain ⟨n,rfl⟩ := ZMod.intCast_surjective c
    refine ⟨n,?_⟩
    change ((F ⟨1,0,0⟩)^2)^n = _
    rw [← zpow_natCast,← zpow_mul,flat_zpow hD F]
    congr 2; push_cast; ring
  have hflat : ∀ p ∈ series G 1, ∃ a w, p = F ⟨a,w,0⟩ := by
    intro p hp
    obtain ⟨x,rfl⟩ := F.surjective p
    have hx := (first_of hD hP F x).mp hp
    exact ⟨x.a,x.k,by congr 1; exact Model.ext rfl rfl hx⟩
  apply le_antisymm
  · rw [series_succ]
    refine sup_le ((Subgroup.closure_le _).mpr ?_) (Subgroup.commutator_le.mpr ?_)
    · rintro _ ⟨p,hp,rfl⟩
      obtain ⟨a,w,rfl⟩ := hflat p hp
      change (F ⟨a,w,0⟩)^2 ∈ Subgroup.zpowers ((F ⟨1,0,0⟩)^2)
      rw [sq (F ⟨a,w,0⟩),← map_mul F,Extract.flat_mul hD]
      change F ⟨a+a,w+w,0⟩ ∈ Subgroup.zpowers ((F ⟨1,0,0⟩)^2)
      rw [vec_twice]
      exact hdouble _ (by rw [map_add,CharTwo.add_self_eq_zero])
    · intro p hp g _
      obtain ⟨a,w,rfl⟩ := hflat p hp
      have h1 : (⁅F ⟨a,w,0⟩,g⁆)⁻¹ = g * F ⟨a,w,0⟩ * g⁻¹ * (F ⟨a,w,0⟩)⁻¹ := by
        rw [commutatorElement_def]; group
      rw [← inv_mem_iff,h1,flat_conj hD F]
      have h2 : ∀ b c : ZMod (2^(h+3)), F ⟨b,w,0⟩ * (F ⟨c,w,0⟩)⁻¹ = F ⟨b-c,0,0⟩ := by
        intro b c
        rw [mul_inv_eq_iff_eq_mul,← map_mul,Extract.flat_mul hD]
        congr 1; exact Model.ext (sub_add_cancel _ _).symm (zero_add _).symm rfl
      rw [h2]
      apply hdouble
      have he : ∀ v, ((D.eps v : ℤ) : F2) = 1 := by
        intro v; unfold Datum.eps; generalize D.sign v = c; revert c; decide
      rw [map_sub,map_add,_root_.map_mul,map_intCast,Model.low_high,he,one_mul,add_zero,sub_self]
  · exact Subgroup.zpowers_le.mpr (sq_mem ((first_of hD hP F _).mpr rfl))

theorem deeper_of (hD : D.Closed) (hP : D.Proper) (F : Model D h ≃* G) (i : ℕ) :
    series G (i+2) = Subgroup.zpowers ((F ⟨1,0,0⟩)^(2^(i+1))) := by
  induction i with
  | zero => simpa using second_of hD hP F
  | succ i ih =>
    have h1 := series_next ih (fun g => by
      rw [← zpow_natCast,flat_zpow hD F,flat_conj hD F]
      have hl : low h (((2^(i+1) : ℕ) : ℤ) : ZMod (2^(h+3))) = 0 := by
        rw [Extract.low_cast]; push_cast
        rw [show (2 : F2) = 0 by decide,zero_pow (by omega)]
      rw [hl,mul_zero,map_zero,add_zero,show high h 0 = 0 by simp [high],add_zero]
      rcases dich (D.sign (F.symm g).v) with h1 | h1
      · left; simp [Datum.eps,h1]
      · right
        rw [← flat_zpow hD F,← zpow_neg,flat_zpow hD F]
        congr 2
        simp only [Datum.eps,h1,show up 1 = 1 by decide]
        push_cast; ring)
    rw [← pow_mul,← pow_succ] at h1
    exact h1

/-- Echte, abgeschlossene Daten liefern Gruppen in Fall I mit der richtigen Gestalt. -/
theorem shape_of (hD : D.Closed) (hP : D.Proper) (F : Model D h ≃* G) :
    Tail G ∧ Shape G d k h := by
  have hor := order_root hD F
  have hd := deeper_of hD hP F
  have hs2 := second_of hD hP F
  have hsm : (F ⟨1,0,0⟩)^2 ∈ series G 2 := by rw [hs2]; exact Subgroup.mem_zpowers _
  generalize F ⟨1,0,0⟩ = t at hor hd hs2 hsm
  have hcard : ∀ i, i ≤ h+3 → Nat.card (Subgroup.zpowers (t^(2^i))) = 2^(h+3-i) := by
    intro i hi
    rw [Nat.card_zpowers,orderOf_pow_of_dvd (by positivity) (by rw [hor]; exact pow_dvd_pow 2 hi),hor,
      Nat.pow_div hi (by decide)]
  have hrel : ∀ i, i+2 ≤ h+3 → (series G (i+3)).relIndex (series G (i+2)) = 2 := by
    intro i hi
    have h1 := Subgroup.relIndex_mul_card (series G (i+3)) (series G (i+2))
    rw [inf_eq_left.mpr (series_antitone (Nat.le_succ (i+2))),hd i,
      hd (i+1),hcard _ (by omega),hcard _ (by omega),
      show h+3-(i+1) = (h+3-(i+1+1))+1 by omega] at h1
    rw [hd i,hd (i+1)]
    exact Nat.eq_of_mul_eq_mul_right (by positivity) (h1.trans (by rw [pow_succ (2) (h+3-(i+1+1)),mul_comm]))
  refine ⟨⟨hrel 0 (by omega),hrel 1 (by omega),⟨h+2+2,?_⟩,?_⟩,?_⟩
  · rw [hd (h+2),show 2^(h+2+1) = 2^(h+3) by rfl,← hor,pow_orderOf_eq_one,
      Subgroup.zpowers_one_eq_bot]
  · refine ⟨t^2,hsm,fun h1 => ?_⟩
    rw [hd 2,← pow_mul] at h1
    have h2 := Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr h1)
    have h3 := hcard 2 (by omega)
    rw [show 2*2 = 2^2 by rfl,h3,show 2+1 = 3 by rfl,hcard 3 (by omega)] at h2
    exact absurd (Nat.le_of_dvd (by positivity) h2)
      (not_le.mpr (Nat.pow_lt_pow_right (by decide) (by omega)))
  · have hfirst : Nat.card (series G 1) = 2^(h+2+(k+1)) := by
      let m : ZMod (2^(h+3)) × Vec k → series G 1 := fun a =>
        ⟨F ⟨a.1,a.2,0⟩,(first_of hD hP F _).mpr rfl⟩
      have hm : Function.Bijective m := by
        constructor
        · intro a b e
          have h1 := F.injective (congrArg Subtype.val e)
          exact Prod.ext (congrArg Model.a h1) (congrArg Model.k h1)
        · rintro ⟨p,hp⟩
          obtain ⟨x,rfl⟩ := F.surjective p
          have hx := (first_of hD hP F x).mp hp
          exact ⟨(x.a,x.k),Subtype.ext (by
            change F ⟨x.a,x.k,0⟩ = F x
            congr 1; exact Model.ext rfl rfl hx.symm)⟩
      rw [← Nat.card_congr (Equiv.ofBijective m hm),Nat.card_prod,Nat.card_zmod,
        show Nat.card (Vec k) = 2^k from Binary.vector_card k,← pow_add]
      congr 1; omega
    refine ⟨?_,hfirst,?_⟩
    · have hk : (classHom F).ker = series G 1 := by
        ext g
        obtain ⟨x,rfl⟩ := F.surjective g
        rw [first_of hD hP F]
        change (F.symm (F x)).v = 0 ↔ _
        rw [F.symm_apply_apply]
      have hs : Function.Surjective (classHom F) := fun v => ⟨F ⟨0,0,v.toAdd⟩,by
        change Multiplicative.ofAdd (F.symm (F _)).v = v
        rw [F.symm_apply_apply]; rfl⟩
      rw [← hk,Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hs).toEquiv]
      exact Binary.vector_card d
    · rw [hs2]
      exact hcard 1 (by omega)

end Image

end Gruppen2048.Chain
