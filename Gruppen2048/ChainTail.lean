module

public import Gruppen2048.ChainFrame
public import Gruppen2048.ChainParent
public import Gruppen2048.Coordinates
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Gruppen in Fall I haben einen Rahmen -/

@[expose] public section

namespace Gruppen2048.Chain

open Gruppen2048.Binary (Vec)
open Model (low high)
open scoped commutatorElement

/-- Komplement einer Involution in einer elementar abelschen Gruppe. -/
theorem exists_complement {E : Type} [Group E] [Finite E] (he : ∀ a : E, a^2 = 1) {z : E}
    (hz : z ≠ 1) {k : ℕ} (hc : Nat.card E = 2^(k+1)) :
    ∃ κ : Multiplicative (Vec k) →* E, Function.Injective κ ∧ (∀ w, κ w ≠ z) ∧
      ∀ a, ∃ w, a = κ w ∨ a = z * κ w := by
  let : CommGroup E := { mul_comm := fun x y =>
    (Commute.of_orderOf_dvd_two (fun g : E => orderOf_dvd_iff_pow_eq_one.mpr (he g)) x y).eq }
  let : Module (ZMod 2) (Additive E) :=
    AddCommGroup.zmodModule (fun y => Additive.toMul.injective (he y.toMul))
  have : Finite (Additive E) := inferInstanceAs (Finite E)
  have : Module.Finite (ZMod 2) (Additive E) := Module.Finite.of_finite
  let y : Additive E := Additive.ofMul z
  have hy : y ≠ 0 := fun h => hz h
  obtain ⟨W,hW⟩ := (Submodule.span (ZMod 2) {y}).exists_isCompl
  have hdim : Module.finrank (ZMod 2) (Additive E) = k+1 := by
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Additive E)
    rw [Nat.card_zmod] at h1
    have h2 : Nat.card (Additive E) = 2^(k+1) := hc
    rw [h2] at h1
    exact (Nat.pow_right_injective (le_refl 2) h1).symm
  have hW1 : Module.finrank (ZMod 2) W = k := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hW
    rw [finrank_span_singleton hy,hdim] at h1
    omega
  let i : Vec k ≃ₗ[ZMod 2] W := LinearEquiv.ofFinrankEq _ _ (by rw [hW1]; simp)
  let κ : Vec k →+ Additive E := (W.subtype.comp i.toLinearMap).toAddMonoidHom
  have hκ : ∀ w, κ w ∈ W := fun w => (i w).2
  refine ⟨AddMonoidHom.toMultiplicative κ,?_,?_,?_⟩
  · intro a b h
    exact i.injective (Subtype.ext h)
  · intro w h
    have h1 : y ∈ W := by
      have : κ w.toAdd = y := h
      rw [← this]; exact hκ _
    have h2 : y ∈ (Submodule.span (ZMod 2) {y}) ⊓ W := ⟨Submodule.mem_span_singleton_self y,h1⟩
    rw [hW.inf_eq_bot] at h2
    exact hy h2
  · intro a
    have h1 : Additive.ofMul a ∈ (Submodule.span (ZMod 2) {y}) ⊔ W := by
      rw [hW.sup_eq_top]; trivial
    obtain ⟨b,hb,w,hw,h2⟩ := Submodule.mem_sup.mp h1
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hb
    obtain ⟨v,hv⟩ := i.surjective ⟨w,hw⟩
    have h3 : κ v = w := congrArg Subtype.val hv
    refine ⟨Multiplicative.ofAdd v,?_⟩
    rcases dich c with h | h
    · left
      rw [h,zero_smul,zero_add,← h3] at h2
      exact h2.symm
    · right
      rw [h,one_smul,← h3] at h2
      exact h2.symm

/-- Quadratwurzeln der Eins in ℤ/2^(h+3). -/
theorem root_of_one {h : ℕ} {r : ZMod (2^(h+3))} (hr : r*r = 1) : ∃ c x : F2, r = turn h c x 1 := by
  obtain ⟨n,rfl⟩ := ZMod.intCast_surjective r
  have h1 : ((n*n-1 : ℤ) : ZMod (2^(h+3))) = 0 := by push_cast; rw [hr,sub_self]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  push_cast at h1
  have hodd : ∃ m, n = 2*m+1 := by
    refine ⟨n/2,?_⟩
    have h2 : (2:ℤ) ∣ n*n-1 := (Dvd.intro (2^(h+2)) (by ring) : (2:ℤ) ∣ 2^(h+3)).trans h1
    rcases Int.emod_two_eq_zero_or_one n with h3 | h3
    · obtain ⟨q,hq⟩ := Int.dvd_of_emod_eq_zero h3
      rw [hq] at h2
      have : (2:ℤ) ∣ 1 := by
        have h4 : (2:ℤ) ∣ 2*q*(2*q) := ⟨q*(2*q),by ring⟩
        have := dvd_sub h4 h2
        convert this using 1; ring
      omega
    · omega
  obtain ⟨m,rfl⟩ := hodd
  have h2 : (2^(h+1) : ℤ) ∣ m*(m+1) := by
    have : (4 * 2^(h+1) : ℤ) ∣ 4*(m*(m+1)) := by convert h1 using 1 <;> ring
    exact (mul_dvd_mul_iff_left (by decide)).mp this
  have hone : low h 1 = 1 := map_one _
  have fin : ∀ (c : F2) (q : ℤ), 2*m+1 = 1 - 2 * up c + 2^(h+2) * q →
      ∃ c x : F2, ((2*m+1 : ℤ) : ZMod (2^(h+3))) = turn h c x 1 := by
    intro c q hq
    refine ⟨c,q,?_⟩
    rw [turn,hone,mul_one,mul_one,← Model.high_int,hq]
    push_cast; ring
  have co : ∀ q : ℤ, ¬ (2:ℤ) ∣ q → IsCoprime (2^(h+1) : ℤ) q := by
    intro q hq
    have : q = 2*(q/2)+1 := by omega
    exact IsCoprime.pow_left ⟨-(q/2),1,by linear_combination this⟩
  by_cases hm : (2:ℤ) ∣ m
  · have h3 : ¬ (2:ℤ) ∣ m+1 := by omega
    obtain ⟨q,hq⟩ := (co _ h3).dvd_of_dvd_mul_right h2
    exact fin 0 q (by rw [hq,up_zero]; ring)
  · obtain ⟨q,hq⟩ := (co _ hm).dvd_of_dvd_mul_left h2
    exact fin 1 q (by
      have : m = 2^(h+1)*q - 1 := by linarith
      rw [this,show up 1 = 1 by decide]; ring)

/-- Die Ordnungen der Schichten in Fall I: d, k+1, dann h+2 Einsen. -/
structure Shape (G : Type) [Group G] (d k h : ℕ) : Prop where
  first : Nat.card (G ⧸ series G 1) = 2^d
  second : Nat.card (series G 1) = 2^(h+2+(k+1))
  rest : Nat.card (series G 2) = 2^(h+2)

theorem Shape.frame {G : Type} [Group G] [Finite G] {d k h : ℕ} (T : Tail G) (S : Shape G d k h) :
    ∃ R : Frame G d k h, ∀ g, R.proj g = 1 ↔ g ∈ series G 1 := by
  classical
  obtain ⟨x,hx⟩ := T.exists_root
  let t : G := x^2
  have ht1 : t ∈ series G 1 := pow_mem_series x 1
  have ht4 : t^2 = x^4 := by change (x^2)^2 = _; rw [← pow_mul]
  have hord2 : orderOf (t^2) = 2^(h+2) := by
    rw [ht4,← Nat.card_zpowers,← T.second_eq hx,S.rest]
  have hord : orderOf t = 2^(h+3) := by
    have h1 : t^(2^(h+3)) = 1 := by
      rw [show 2^(h+3) = 2*2^(h+2) by ring,pow_mul,← hord2,pow_orderOf_eq_one]
    refine orderOf_eq_prime_pow (p := 2) (n := h+2) ?_ h1
    intro h2
    rw [show 2^(h+2) = 2*2^(h+1) by ring,pow_mul] at h2
    have h3 := orderOf_dvd_of_pow_eq_one h2
    rw [hord2] at h3
    exact absurd (Nat.le_of_dvd (by positivity) h3)
      (not_le.mpr (Nat.pow_lt_pow_right (by decide) (by omega)))
  -- Exponentenabbildung
  let τ : Multiplicative (ZMod (2^(h+3))) →* G := AddMonoidHom.toMultiplicativeLeft
    (ZMod.lift (2^(h+3)) ⟨(zmultiplesHom (Additive G)) (Additive.ofMul t),by
      change Additive.ofMul (t ^ ((2^(h+3) : ℕ) : ℤ)) = 0
      rw [zpow_natCast,← hord,pow_orderOf_eq_one]; rfl⟩)
  have hτ : ∀ n : ℤ, τ (Multiplicative.ofAdd ((n : ℤ) : ZMod (2^(h+3)))) = t^n := by
    intro n
    change Additive.toMul (ZMod.lift (2^(h+3)) _ ((n : ℤ) : ZMod (2^(h+3)))) = _
    rw [ZMod.lift_coe]; rfl
  have hτinj : Function.Injective τ := by
    rw [injective_iff_map_eq_one]
    intro a ha
    obtain ⟨n,hn⟩ := ZMod.intCast_surjective a.toAdd
    have h1 : t^n = 1 := by rw [← hτ,hn]; exact ha
    have h2 := orderOf_dvd_iff_zpow_eq_one.mpr h1
    rw [hord] at h2
    have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd n (2^(h+3))).mpr h2
    rw [hn] at h3
    exact h3
  -- Ω und sein Komplement
  let z : G := t^(2^(h+2))
  have hz1 : z ≠ 1 := by
    intro h1
    have h2 := orderOf_dvd_of_pow_eq_one h1
    rw [hord] at h2
    exact absurd (Nat.le_of_dvd (by positivity) h2)
      (not_le.mpr (Nat.pow_lt_pow_right (by decide) (by omega)))
  have hz2 : z^2 = 1 := by
    change (t^(2^(h+2)))^2 = 1
    rw [← pow_mul,← pow_succ,← hord,pow_orderOf_eq_one]
  have hzo : z ∈ omega T := ⟨pow_mem ht1 _,hz2⟩
  have zcyc : ∀ n : ℤ, (t^n)^2 = 1 → t^n = 1 ∨ t^n = z := by
    intro n hn
    rw [← zpow_natCast,← zpow_mul] at hn
    have h1 := orderOf_dvd_iff_zpow_eq_one.mpr hn
    rw [hord] at h1
    push_cast at h1
    rw [show (2:ℤ)^(h+3) = 2^(h+2)*2 by ring] at h1
    obtain ⟨q,hq⟩ := (mul_dvd_mul_iff_right (by decide)).mp h1
    have h2 : t^n = z^q := by
      rw [hq,zpow_mul]; congr 1
      change _ = t^(2^(h+2)); rw [← zpow_natCast]; push_cast; rfl
    rcases Int.even_or_odd' q with ⟨r,h3 | h3⟩
    · left; rw [h2,h3,zpow_mul]
      rw [show z^(2:ℤ) = 1 by rw [zpow_ofNat,hz2],one_zpow]
    · right; rw [h2,h3,zpow_add,zpow_mul,show z^(2:ℤ) = 1 by rw [zpow_ofNat,hz2],one_zpow,one_mul,zpow_one]
  have hcom : ∀ p ∈ series G 1, ∀ q ∈ series G 1, Commute p q := fun p hp q hq => T.commutative hp hq
  -- Bewegung der Involutionen
  have hinvol : ∀ g, ∀ n ∈ omega T, ∃ y : F2, g * n * g⁻¹ = t^(2^(h+2) * up y : ℤ) * n := by
    intro g n hn
    obtain ⟨h1,h2,h3,_⟩ := T.involution hn.1 hn.2 g
    rw [T.third_eq hx,show x^8 = t^4 by change _ = (x^2)^4; rw [← pow_mul]] at h1
    obtain ⟨j,hj⟩ := h1
    have hj : (t^4)^j = ⁅n,g⁆ := hj
    have hj' : ⁅n,g⁆ = t^(4*j) := by rw [← hj,zpow_mul,zpow_ofNat]
    rw [hj'] at h2
    have h4 : g * n * g⁻¹ = ⁅n,g⁆⁻¹ * n := by simp only [commutatorElement_def]; group
    rw [h4,hj']
    rcases zcyc _ h2 with h5 | h5
    · exact ⟨0,by rw [h5,up_zero,mul_zero,zpow_zero,inv_one]⟩
    · refine ⟨1,?_⟩
      rw [h5,show up 1 = 1 by decide,mul_one]
      congr 1
      have h6 : z⁻¹ = z := inv_eq_of_mul_eq_one_right (by rw [← sq,hz2])
      rw [h6]
      change t^(2^(h+2)) = _
      rw [← zpow_natCast]; push_cast; rfl
  have htconj : ∀ g, ∃ n : ℤ, g * t * g⁻¹ = t^n := by
    intro g
    obtain ⟨n,hn,j,hs,hp⟩ := T.split hx (Binary.comm_mem g x)
    have h1 : g * x * g⁻¹ = n * t^j * x := by rw [← hp]; simp only [commutatorElement_def]; group
    obtain ⟨y,hy⟩ := hinvol x n ⟨hn,hs⟩
    have h2 : g * t * g⁻¹ = (g*x*g⁻¹)^2 := by change g * x^2 * _ = _; rw [conj_pow]
    refine ⟨j + 2^(h+2) * up y + j + 1,?_⟩
    have hxt : x * t^j * x⁻¹ = t^j := by
      have : Commute x (t^j) := ((Commute.refl x).pow_right 2).zpow_right j
      rw [this.eq,mul_inv_cancel_right]
    have h3 : (n * t^j * x)^2 = n * t^j * ((x*n*x⁻¹) * (x * t^j * x⁻¹)) * x^2 := by
      rw [sq]; simp only [sq]; group
    rw [h2,h1,h3,hy,hxt]
    have hc := hcom _ hn _ (zpow_mem ht1 (j + 2^(h+2) * up y))
    calc n * t^j * (t^(2^(h+2) * up y : ℤ) * n * t^j) * x^2
        = n * t^(j + 2^(h+2) * up y) * n * t^j * t := by rw [zpow_add]; change _ = _ * x^2; group
      _ = t^(j + 2^(h+2) * up y) * (n * n) * t^j * t := by rw [hc.eq]; group
      _ = _ := by rw [← sq,hs,mul_one,zpow_add_one,zpow_add t (j + _) j]
  have hnorm : (Subgroup.zpowers t).Normal := ⟨by
    rintro _ ⟨m,rfl⟩ g
    obtain ⟨n,hn⟩ := htconj g
    refine ⟨n*m,?_⟩
    change t^(n*m) = g * t^m * g⁻¹
    rw [← conj_zpow,hn,zpow_mul]⟩
  -- |Ω| = 2^(k+1)
  have hocard : Nat.card (omega T) = 2^(k+1) := by
    let m : Subgroup.zpowers t × omega T → series G 1 := fun a =>
      ⟨a.1.1 * a.2.1,mul_mem ((Subgroup.zpowers_le.mpr ht1) a.1.2) a.2.2.1⟩
    have hsup : Subgroup.zpowers t ⊔ omega T = series G 1 := by
      apply le_antisymm (sup_le (Subgroup.zpowers_le.mpr ht1) (show omega T ≤ series G 1 from fun n hn => hn.1))
      intro p hp
      obtain ⟨n,hn,j,hs,rfl⟩ := T.split hx hp
      exact mul_mem (Subgroup.mem_sup_right ⟨hn,hs⟩) (Subgroup.mem_sup_left ⟨j,rfl⟩)
    have hinf : Subgroup.zpowers t ⊓ omega T = Subgroup.zpowers z := by
      apply le_antisymm
      · rintro _ ⟨⟨n,rfl⟩,hn⟩
        rcases zcyc n hn.2 with h1 | h1
        · change t^n ∈ _; rw [h1]; exact one_mem _
        · change t^n ∈ _; rw [h1]; exact Subgroup.mem_zpowers z
      · exact Subgroup.zpowers_le.mpr ⟨⟨_,zpow_natCast _ _⟩,hzo⟩
    have hzc : Nat.card (Subgroup.zpowers z) = 2 := by
      rw [Nat.card_zpowers]; exact orderOf_eq_prime hz2 hz1
    have h1 := Subgroup.relIndex_mul_card (Subgroup.zpowers t ⊓ omega T) (omega T)
    have h2 := Subgroup.relIndex_mul_card (Subgroup.zpowers t) (series G 1)
    have h3 : (Subgroup.zpowers t).relIndex (series G 1) = (Subgroup.zpowers t).relIndex (omega T) := by
      rw [← hsup,sup_comm]; exact Subgroup.relIndex_sup_right _ _
    rw [inf_assoc,inf_idem,Subgroup.inf_relIndex_right,hinf,hzc] at h1
    rw [inf_eq_left.mpr (Subgroup.zpowers_le.mpr ht1),h3,Nat.card_zpowers,hord,S.second] at h2
    rw [← h1]
    have h4 : 2^(h+2) * ((Subgroup.zpowers t).relIndex (omega T) * 2) = 2^(h+2) * 2^(k+1) := by
      rw [← pow_add,← h2]; ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) h4
  obtain ⟨κ,hκi,hκz,hκs⟩ := exists_complement (E := omega T) (fun a => Subtype.ext a.2.2)
    (z := ⟨z,hzo⟩) (fun h1 => hz1 (congrArg Subtype.val h1)) hocard
  let ι : Multiplicative (Vec k) →* G := (omega T).subtype.comp κ
  have hι : ∀ w, ι w ∈ omega T := fun w => (κ w).2
  have hτ1 : ∀ a, τ a ∈ series G 1 := by
    intro a
    obtain ⟨n,hn⟩ := ZMod.intCast_surjective a.toAdd
    have : τ a = t^n := by rw [← hτ,hn]; rfl
    rw [this]; exact zpow_mem ht1 n
  let inc : Multiplicative (ZMod (2^(h+3)) × Vec k) →* G := {
    toFun := fun a => τ (Multiplicative.ofAdd a.toAdd.1) * ι (Multiplicative.ofAdd a.toAdd.2)
    map_one' := by
      change τ 1 * ι 1 = 1
      rw [map_one,map_one,one_mul]
    map_mul' := by
      intro a b
      change τ (Multiplicative.ofAdd a.toAdd.1 * Multiplicative.ofAdd b.toAdd.1) *
        ι (Multiplicative.ofAdd a.toAdd.2 * Multiplicative.ofAdd b.toAdd.2) = _
      rw [map_mul,map_mul]
      have h1 := hcom _ (hτ1 (Multiplicative.ofAdd b.toAdd.1)) _ (hι (Multiplicative.ofAdd a.toAdd.2)).1
      exact h1.mul_mul_mul_comm _ _ }
  have hincA : ∀ n : ℤ, inc (Multiplicative.ofAdd (((n : ℤ) : ZMod (2^(h+3))),0)) = t^n := by
    intro n
    change τ _ * ι 1 = _
    rw [map_one,mul_one]; exact hτ n
  have hincK : ∀ w, inc (Multiplicative.ofAdd (0,w)) = ι (Multiplicative.ofAdd w) := by
    intro w
    change τ 1 * _ = _
    rw [map_one,one_mul]; rfl
  have hinj : Function.Injective inc := by
    rw [injective_iff_map_eq_one]
    intro a ha
    obtain ⟨n,hn⟩ := ZMod.intCast_surjective a.toAdd.1
    have h1 : t^n * ι (Multiplicative.ofAdd a.toAdd.2) = 1 := by
      rw [← hτ,hn]; exact ha
    have h2 : ι (Multiplicative.ofAdd a.toAdd.2) = (t^n)⁻¹ := (inv_eq_of_mul_eq_one_right h1).symm
    have h3 : (t^n)^2 = 1 := by
      have := (hι (Multiplicative.ofAdd a.toAdd.2)).2
      rw [h2,inv_pow] at this; exact inv_eq_one.mp this
    rcases zcyc n h3 with h4 | h4
    · rw [h4,inv_one] at h2
      have h5 : κ (Multiplicative.ofAdd a.toAdd.2) = κ 1 := by
        rw [map_one]; exact Subtype.ext h2
      have h6 := hκi h5
      have h7 : τ (Multiplicative.ofAdd a.toAdd.1) = τ 1 := by
        rw [map_one,← hn,hτ,h4]
      have h8 := hτinj h7
      have h9 : a.toAdd = 0 := Prod.ext h8 h6
      exact h9
    · refine absurd (Subtype.ext ?_) (hκz (Multiplicative.ofAdd a.toAdd.2))
      change ι _ = z
      rw [h2,h4]
      exact inv_eq_of_mul_eq_one_right (by rw [← sq,hz2])
  have hsurj : ∀ p ∈ series G 1, ∃ a, inc a = p := by
    intro p hp
    obtain ⟨n,hn,j,hs,rfl⟩ := T.split hx hp
    obtain ⟨w,hw⟩ := hκs ⟨n,hn,hs⟩
    have key : ∃ i : ℤ, n = t^i * ι w := by
      rcases hw with h1 | h1
      · exact ⟨0,by rw [zpow_zero,one_mul]; exact congrArg Subtype.val h1⟩
      · refine ⟨((2^(h+2) : ℕ) : ℤ),?_⟩
        rw [zpow_natCast]; exact congrArg Subtype.val h1
    obtain ⟨i,hi⟩ := key
    refine ⟨Multiplicative.ofAdd (((i+j : ℤ) : ZMod (2^(h+3))),w.toAdd),?_⟩
    change τ (Multiplicative.ofAdd ((i+j : ℤ) : ZMod (2^(h+3)))) * ι w = n * t^j
    rw [hτ,hi,zpow_add,mul_assoc,mul_assoc]
    congr 1
    exact hcom _ (zpow_mem ht1 j) _ (hι w).1
  -- Projektion
  have hel := elementary_iso (S.first.trans (Binary.vector_card d).symm) (Binary.quotient_sq (G := G))
    Binary.vector_sq
  obtain ⟨b⟩ := hel
  let π : G →* Multiplicative (Vec d) := b.toMonoidHom.comp (QuotientGroup.mk' (series G 1))
  have hπ : ∀ g, π g = 1 ↔ g ∈ series G 1 := by
    intro g
    change b (QuotientGroup.mk' (series G 1) g) = 1 ↔ _
    rw [map_eq_one_iff b b.injective]
    exact QuotientGroup.eq_one_iff g
  refine ⟨{
    proj := π
    onto := b.surjective.comp (QuotientGroup.mk'_surjective _)
    inc := inc
    inj := hinj
    exact := fun g => ?_
    turns := fun g => ?_
    moves := fun g w => ?_ },hπ⟩
  · rw [hπ]
    refine ⟨fun hg => hsurj g hg,?_⟩
    rintro ⟨a,rfl⟩
    exact mul_mem (hτ1 _) (hι _).1
  · obtain ⟨n,hn⟩ := htconj g
    have hpow : ∀ j : ℤ, g * t^j * g⁻¹ = t^(n*j) := by
      intro j; rw [← conj_zpow,hn,zpow_mul]
    have h1 : ((n : ℤ) : ZMod (2^(h+3))) * n = 1 := by
      have h2 : g * (g * t * g⁻¹) * g⁻¹ = t := by
        have h3 := hcom _ (Binary.sq_mem g) _ ht1
        calc _ = g^2 * t * (g^2)⁻¹ := by rw [sq]; group
          _ = t := by rw [h3.eq,mul_inv_cancel_right]
      rw [hn,hpow] at h2
      have h4 : t^(n*n) = t^(1:ℤ) := by rw [h2,zpow_one]
      rw [← hτ,← hτ] at h4
      have h5 : ((n*n : ℤ) : ZMod (2^(h+3))) = ((1:ℤ) : ZMod (2^(h+3))) := hτinj h4
      push_cast at h5; exact h5
    obtain ⟨c,y,hcy⟩ := root_of_one h1
    refine ⟨c,y,fun a => ?_⟩
    obtain ⟨j,rfl⟩ := ZMod.intCast_surjective a
    have h2 : turn h c y (j : ZMod (2^(h+3))) = ((n*j : ℤ) : ZMod (2^(h+3))) := by
      push_cast
      rw [hcy]
      have hone : low h 1 = 1 := map_one _
      rw [turn,turn,hone,mul_one,mul_one,add_mul]
      congr 1
      unfold high
      rw [Extract.low_cast,← Int.cast_mul]
      have e1 := Model.high_int h (up y * j)
      rw [show ((up y * j : ℤ) : F2) = y * (j : F2) by rw [Int.cast_mul,up_cast]] at e1
      unfold high at e1
      rw [← e1]; congr 1; ring
    rw [hincA,hpow,h2,hincA]
  · obtain ⟨y,hy⟩ := hinvol g _ (hι (Multiplicative.ofAdd w))
    refine ⟨y,?_⟩
    rw [hincK,hy]
    change _ = τ (Multiplicative.ofAdd (high h y)) * ι (Multiplicative.ofAdd w)
    congr 1
    exact (hτ _).symm

/-- Jede endliche Gruppe in Fall I ist eines der Modelle. -/
theorem Shape.model {G : Type} [Group G] [Finite G] {d k h : ℕ} (T : Tail G) (S : Shape G d k h) :
    ∃ D : Datum (Vec d) (Vec k), D.Closed ∧
      ∃ F : Model D h ≃* G, ∀ x, F x ∈ series G 1 ↔ x.v = 0 := by
  obtain ⟨R,hR⟩ := S.frame T
  obtain ⟨D,hD,F,hF⟩ := R.exists_model
  refine ⟨D,hD,F,fun x => ?_⟩
  rw [← hR,hF]; rfl

end Gruppen2048.Chain
