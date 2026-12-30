module

public import Gruppen2048.ThirdSingleTail
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Lange Einserschwänze mit zyklischem P₂

Aus der dritten Schicht an seien alle Schichten eindimensional, und ein Element
aus P₂ habe sein Quadrat außerhalb von P₄. Dann ist P₂ von x⁴ erzeugt. Die
Frattinigruppe ist abelsch und das Produkt aus ⟨x²⟩ und ihren Elementen vom
Quadrat eins. Deren Kommutatoren mit beliebigen Elementen haben Quadrat eins.
-/

@[expose] public section

namespace Gruppen2048.Chain

open scoped commutatorElement
open LastPair ThirdSingle

variable {G : Type} [Group G]

/-- Aus [n,x] = x^(8j) folgt durch zweimalige Konjugation bereits [n,x]² = 1. -/
theorem bracket_root_sq {x n : G} {m : ℕ} (hx : x ^ 2 ^ m = 1)
    (hn : Commute (n ^ 2) x) (hb : ⁅n,x⁆ ∈ Subgroup.zpowers (x ^ 8)) : ⁅n,x⁆ ^ 2 = 1 := by
  obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp hb
  have hc : n * x * n⁻¹ = x ^ (1+8*j) := by
    have : n * x * n⁻¹ = ⁅n,x⁆ * x := by rw [commutatorElement_def]; group
    rw [this,← hj]; group
  have htwice : x ^ ((1+8*j)*(1+8*j)) = x := by
    rw [zpow_mul,← hc,conj_zpow,← hc]
    have := hn.eq
    calc n * (n*x*n⁻¹) * n⁻¹ = n^2 * x * (n^2)⁻¹ := by rw [sq]; group
      _ = x := by rw [this,mul_inv_cancel_right]
  have hz : (x ^ (16*j)) ^ (1+4*j) = 1 := by
    have : x ^ ((1+8*j)*(1+8*j)) * x⁻¹ = 1 := by rw [htwice,mul_inv_cancel]
    rw [← this,← zpow_mul,← zpow_neg_one,← zpow_add]
    congr 1; ring
  have hp : (x ^ (16*j)) ^ (2^m : ℕ) = 1 := by
    rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,hx,one_zpow]
  have hodd : IsCoprime ((2^m : ℕ) : ℤ) (1+4*j) := by
    push_cast
    exact IsCoprime.pow_left ⟨-2*j,1,by ring⟩
  obtain ⟨a,b,hab⟩ := hodd
  have : x ^ (16*j) = 1 := by
    rw [← zpow_one (x ^ (16*j)),← hab,zpow_add,mul_comm b,zpow_mul (x^(16*j)) (1+4*j) b,hz,
      mul_comm a,zpow_mul (x^(16*j)) _ a,zpow_natCast,hp,one_zpow,one_zpow,mul_one]
  rw [← hj,← this]; group

theorem commute_square {x n : G} (hb : ⁅n,x⁆ ∈ Subgroup.zpowers (x ^ 8))
    (hs : ⁅n,x⁆ ^ 2 = 1) : Commute n (x ^ 2) := by
  obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp hb
  have hcx : Commute ⁅n,x⁆ x := by
    rw [← hj]
    exact ((Commute.refl x).pow_left 8).zpow_left j
  have hc : n * x * n⁻¹ = ⁅n,x⁆ * x := by rw [commutatorElement_def]; group
  have : n * x^2 * n⁻¹ = x^2 := by
    rw [← conj_pow,hc,hcx.mul_pow,hs,one_mul]
  exact mul_inv_eq_iff_eq_mul.mp this

/-- Ein Element vom Quadrat eins, das ⟨c⟩ zentralisiert und dessen Kommutator
mit g in der normalen Gruppe ⟨c⟩ liegt, vertauscht mit g². -/
theorem involution {n g c : G} (hN : (Subgroup.zpowers c).Normal) (hn : n ^ 2 = 1)
    (hc : Commute n c) (hb : ⁅n,g⁆ ∈ Subgroup.zpowers c) :
    ⁅n,g⁆ ^ 2 = 1 ∧ Commute ⁅n,g⁆ g ∧ Commute n (g ^ 2) := by
  obtain ⟨s,hs⟩ := Subgroup.mem_zpowers_iff.mp hb
  have hnf : Commute n ⁅n,g⁆ := by rw [← hs]; exact hc.zpow_right s
  have hng : n * g * n⁻¹ = ⁅n,g⁆ * g := by rw [commutatorElement_def]; group
  have hf : ⁅n,g⁆ ^ 2 = 1 := by
    have h1 : n * (n*g*n⁻¹) * n⁻¹ = g := by
      calc _ = n^2 * g * (n^2)⁻¹ := by rw [sq]; group
        _ = g := by rw [hn]; group
    have h2 : n * (⁅n,g⁆*g) * n⁻¹ = ⁅n,g⁆ * (⁅n,g⁆ * g) := by
      rw [← hng]
      calc n * (n*g*n⁻¹) * n⁻¹ = n * ⁅n,g⁆ * g * n⁻¹ := by rw [hng]; group
        _ = ⁅n,g⁆ * (n*g*n⁻¹) := by rw [hnf.eq]; group
    rw [← hng,h1,hng,← mul_assoc] at h2
    rw [sq]
    exact (mul_eq_right.mp h2.symm)
  obtain ⟨r,hr⟩ := Subgroup.mem_zpowers_iff.mp (hN.conj_mem c (Subgroup.mem_zpowers c) g)
  have hpow : g * ⁅n,g⁆ * g⁻¹ = ⁅n,g⁆ ^ r := by
    rw [← hs,← conj_zpow,← hr,← zpow_mul,← zpow_mul,mul_comm]
  have hfg : Commute ⁅n,g⁆ g := by
    have hz : g * ⁅n,g⁆ * g⁻¹ = ⁅n,g⁆ := by
      rcases Int.even_or_odd' r with ⟨k,rfl | rfl⟩
      · rw [zpow_mul,zpow_ofNat,hf,one_zpow] at hpow
        have : ⁅n,g⁆ = 1 := by simpa using conj_eq_one_iff.mp hpow
        rw [this]; group
      · rw [hpow,zpow_add,zpow_mul,zpow_ofNat,hf,one_zpow,one_mul,zpow_one]
    exact (mul_inv_eq_iff_eq_mul.mp hz).symm
  refine ⟨hf,hfg,?_⟩
  have : n * g^2 * n⁻¹ = g^2 := by rw [← conj_pow,hng,hfg.mul_pow,hf,one_mul]
  exact mul_inv_eq_iff_eq_mul.mp this

end Gruppen2048.Chain
