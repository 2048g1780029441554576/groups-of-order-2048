module
public import Gruppen2048.FlatLLevel

/-! Die Reihenfiltration der Familie ist von den quadratischen
Koeffizienten unabhängig. -/
@[expose] public section
namespace Gruppen2048.Flat.L.Data

open scoped commutatorElement
open Gruppen2048.Flat.L.LayerFacts
variable [hfacts : LayerFacts]
include hfacts
open Binary Chain PC LastPair ThirdSingle
variable {d n : ℕ} (a : Data d)

theorem upper (hn : 1 ≤ n) (hl : n ≤ 6) : series a.M n ≤ a.D n := by
  induction n, hn using Nat.le_induction with
  | base => exact a.first
  | succ n hn ih =>
    have hh := ih (by omega)
    apply (generated _).mpr
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨k,hk,rfl⟩ := hh hx
      have hd := (memH (by omega : n ≤ 6)).mp hk
      rw [← map_pow,a.memD,memH hl]
      exact le_trans (by omega : n+1 ≤ min 6 (dep k+2)) (dep_sq _ k (by omega))
    rintro ⟨x,hx⟩ g
    obtain ⟨k,hk,rfl⟩ := hh hx
    have hd := (memH (by omega : n ≤ 6)).mp hk
    have hm : k * (act (a.t g.v) k)⁻¹ ∈ H a.i (n+1) :=
      (memH hl).mpr (le_trans (by omega : n+1 ≤ min 6 (dep k+1)) (dep_act _ k _ (by omega)))
    have he : ⁅a.j k,a.fac.lift g.v⁆ = a.j (k * (act (a.t g.v) k)⁻¹) := by
      rw [commutatorElement_def,map_mul,map_inv]
      have ht := a.lift_j g.v k
      have h' : a.fac.lift g.v * (a.j k)⁻¹ = (a.j (act (a.t g.v) k))⁻¹ * a.fac.lift g.v := by
        rw [eq_inv_mul_iff_mul_eq,← mul_assoc,← ht,mul_inv_cancel_right]
      rw [mul_assoc (a.j k),h']
      group
    have hr := mul_mem (H_br hn hl hk g.a)
      ((H_normal (by omega : 1 ≤ n+1)).conj_mem _ hm g.a)
    have hu := a.memD.mpr hr
    rw [map_mul,map_commutatorElement,map_mul,map_mul,map_inv] at hu
    change ⁅a.j k,g⁆ ∈ _
    rw [← a.decode g,commutatorElement_mul_right_eq_mul_conj,he]
    simpa only [mul_assoc] using hu

theorem lower : ∀ n : ℕ, 1 ≤ n → n ≤ 6 → ∀ k : K a.i, n ≤ dep k → a.j k ∈ series a.M n := by
  obtain ⟨x,hx⟩ := a.mark
  have h₁ : a.j (g₁ a.i (a.t x)) ∈ series a.M 1 := by
    have he : a.j (g₁ a.i (a.t x)) = ⁅a.fac.lift x,a.j z⁆ := by
      rw [g₁,map_mul,map_inv,commutatorElement_def,a.lift_j,mul_inv_cancel_right]
    rw [he]
    exact comm_mem _ _
  have h₂ : a.j (g₂ a.i (a.t x)) ∈ series a.M 2 := by
    rw [g₂,map_commutatorElement]
    exact br_mem h₁ _
  have h₃ : a.j (g₃ a.i (a.t x)) ∈ series a.M 3 := by
    rw [g₃,map_commutatorElement]
    exact br_mem h₂ _
  have h₄ : a.j (g₄ a.i (a.t x)) ∈ series a.M 4 := by
    rw [g₄,map_commutatorElement]
    exact br_mem h₃ _
  have h₅ : a.j (g₅ a.i (a.t x)) ∈ series a.M 5 := by
    rw [g₅,map_commutatorElement]
    exact br_mem h₄ _
  have low₅ (k : K a.i) (hk : 5 ≤ dep k) : a.j k ∈ series a.M 5 := by
    rcases deep₅ _ _ hx k hk with rfl|rfl
    · rw [map_one]; exact one_mem _
    exact h₅
  have low₄ (k : K a.i) (hk : 4 ≤ dep k) : a.j k ∈ series a.M 4 := by
    rcases deep₄ _ _ hx k hk with h|h
    · exact series_antitone (by decide : 4 ≤ 5) (low₅ _ h)
    apply ((series a.M 4).mul_mem_cancel_right h₄).mp
    rw [← map_mul]
    exact series_antitone (by decide : 4 ≤ 5) (low₅ _ h)
  have low₃ (k : K a.i) (hk : 3 ≤ dep k) : a.j k ∈ series a.M 3 := by
    rcases deep₃ _ _ hx k hk with h|h
    · exact series_antitone (by decide : 3 ≤ 4) (low₄ _ h)
    apply ((series a.M 3).mul_mem_cancel_right h₃).mp
    rw [← map_mul]
    exact series_antitone (by decide : 3 ≤ 4) (low₄ _ h)
  have low₂ (k : K a.i) (hk : 2 ≤ dep k) : a.j k ∈ series a.M 2 := by
    rcases deep₂ _ _ hx k hk with h|h
    · exact series_antitone (by decide : 2 ≤ 3) (low₃ _ h)
    apply ((series a.M 2).mul_mem_cancel_right h₂).mp
    rw [← map_mul]
    exact series_antitone (by decide : 2 ≤ 3) (low₃ _ h)
  have low₁ (k : K a.i) (hk : 1 ≤ dep k) : a.j k ∈ series a.M 1 := by
    have hz : a.j (z^2) ∈ series a.M 1 := by rw [map_pow]; exact Binary.sq_mem _
    rcases deep₁ _ _ hx k hk with h|h|h|h
    · exact series_antitone (by decide : 1 ≤ 2) (low₂ _ h)
    · apply ((series a.M 1).mul_mem_cancel_right h₁).mp
      rw [← map_mul]
      exact series_antitone (by decide : 1 ≤ 2) (low₂ _ h)
    · apply ((series a.M 1).mul_mem_cancel_right hz).mp
      rw [← map_mul]
      exact series_antitone (by decide : 1 ≤ 2) (low₂ _ h)
    · apply ((series a.M 1).mul_mem_cancel_right h₁).mp
      apply ((series a.M 1).mul_mem_cancel_right hz).mp
      rw [← map_mul,← map_mul]
      exact series_antitone (by decide : 1 ≤ 2) (low₂ _ h)
  intro n hn hl k hk
  interval_cases n
  · exact low₁ _ hk
  · exact low₂ _ hk
  · exact low₃ _ hk
  · exact low₄ _ hk
  · exact low₅ _ hk
  rw [dep_last _ k hk,map_one]
  exact one_mem _

theorem series_eq (hn : 1 ≤ n) (hl : n ≤ 6) : series a.M n = a.D n := by
  refine le_antisymm (a.upper hn hl) ?_
  rintro _ ⟨k,hk,rfl⟩
  exact a.lower _ hn hl k ((memH hl).mp hk)

theorem card : Nat.card a.M = 128 * 2^d := by
  rw [Nat.card_congr a.split,Nat.card_prod,Third.carrier_card_vec]
  have e : K a.i ≃ Fin 128 := ⟨K.x,K.mk,fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr e,Nat.card_fin]

theorem shape : Shape a.M (d+1) 2 2 := by
  constructor
  · intro n
    by_cases h : n = 0
    · subst n
      rw [series_zero,Subgroup.card_top,a.card]
      simp [layers,pow_add]
      ring
    by_cases hl : n ≤ 6
    · have h1 : 1 ≤ n := by omega
      rw [a.series_eq h1 hl,a.card_D h1 hl]
      interval_cases n <;> rfl
    have hb : series a.M n = ⊥ := by
      apply eq_bot_iff.mpr
      refine (series_antitone (by omega : 6 ≤ n)).trans ?_
      rw [a.series_eq (by decide) (by decide)]
      rintro _ ⟨k,hk,rfl⟩
      rw [dep_last _ k hk,map_one]
      exact one_mem _
    rw [hb,Subgroup.card_bot,List.drop_eq_nil_of_le (by simp [layers]; omega)]
    rfl
  · intro x hx
    obtain ⟨k,hk,rfl⟩ := a.upper (by decide : 1 ≤ 2) (by decide) hx
    rw [← map_pow]
    have hd : 2 ≤ dep k := hk
    exact a.lower 4 (by decide) (by decide) _ (le_trans
      (by omega : 4 ≤ min 6 (dep k + 2)) (dep_sq _ k (by omega)))

end Gruppen2048.Flat.L.Data
