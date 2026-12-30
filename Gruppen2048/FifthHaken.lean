module

public import Gruppen2048.FifthOver
public import Gruppen2048.Kern432Fiber

/-! Anschluss an die Fasern des Profils [4,3,2,1,1] (`Kern432.Fiber`). -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth.Sym

open PC Ext Descent State Fifth.Full LastPair ThirdSingle Chain

variable {Q : Type} [Group Q] [Finite Q] {rs : Code} {xs : List Q} {gs : List ℕ} {J m L e : ℕ} {UP UB UA : List UC} {w1 : List (List ℕ)} {w2 : ℕ × ℕ}

theorem last_card (hx : rs.length = 8) (hp : PC.Presents rs xs) (k r : ℕ) (hk : k + r = 8) : Nat.card (lastGens xs k) = 2^r := by
  have hl := Relations.length hp.rels
  have e8 : 2^k * 2^r = 2^rs.length := by rw [← pow_add,hk,hx]
  let g : Fin (2^r) → lastGens xs k := fun i => ⟨PC.word xs (2^k*i.val),last_word xs k (by omega) (Nat.mul_mod_right _ _)⟩
  have hb : Function.Bijective g := by
    constructor
    · intro i j h
      have hlt (i : Fin (2^r)) : 2^k*i.val < 2^rs.length := by rw [← e8]; exact Nat.mul_lt_mul_of_pos_left i.2 (Nat.two_pow_pos k)
      have := hp.bij.1 (a₁ := ⟨_,hlt i⟩) (a₂ := ⟨_,hlt j⟩) (congrArg Subtype.val h)
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k) (congrArg Fin.val this))
    · rintro ⟨x,hx'⟩
      obtain ⟨n,hn,h0,rfl⟩ := last_code hp k (by omega) hx'
      obtain ⟨i,rfl⟩ := Nat.dvd_of_mod_eq_zero h0
      rw [← e8] at hn
      exact ⟨⟨i,Nat.lt_of_mul_lt_mul_left hn⟩,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hb),Nat.card_fin]

/-- Gruppen über einem Kern haben das Profil [4,3,2,1,1]. -/
theorem over_profile (K : Core rs gs J m UP UB L e UA w1 w2) {a : Law 2048} (hG : Over rs (Carrier a)) : profile (isoType a) = [4,3,2,1,1] := by
  obtain ⟨h,zs,hz⟩ := hG
  obtain ⟨h1,h2,_⟩ := K.series hz
  have hq : Nat.card (Carrier a ⧸ radical h.toFive) = 256 := by
    rw [← Nat.card_congr hz.indexEquiv,Nat.card_fin,K.len]; rfl
  have hr : Nat.card (radical h.toFive) = 8 := by
    have := (radical h.toFive).card_eq_card_quotient_mul_card_subgroup
    rw [order_law,hq] at this; omega
  have k1 := series_quotient_card_mul (i := 1) ((radical_le h.toFive).trans (series_antitone (by decide : 1 ≤ 2)))
  have k2 := series_quotient_card_mul (i := 2) (radical_le h.toFive)
  rw [h1,last_card K.len hz 4 4 rfl,hr,order_series] at k1
  rw [h2,last_card K.len hz 7 1 rfl,hr,order_series] at k2
  have k4 := h.four
  have k3 := Subgroup.relIndex_mul_card (series (Carrier a) 4) (series (Carrier a) 3)
  rw [inf_eq_left.mpr (series_antitone (Nat.le_succ 3)),h.three,k4,order_series] at k3
  rw [order_series] at k4
  have inj {i j : ℕ} (hh : 2^i = 2^j) : i = j := Nat.pow_right_injective le_rfl hh
  have w1 : weight (isoType a) 1 = 7 := inj (k1.symm.trans (by decide))
  have w2 : weight (isoType a) 2 = 4 := inj (k2.symm.trans (by decide))
  have w3 : weight (isoType a) 3 = 2 := inj (k3.symm.trans (by decide))
  have w4 : weight (isoType a) 4 = 1 := inj (k4.trans (by decide))
  have w5 : weight (isoType a) 5 = 0 := (weight_zero_iff a 5).mpr h.ends
  have hh : height (isoType a) = 5 := le_antisymm ((height_le_iff _ _).mpr w5) (by
    by_contra hn
    have := (height_le_iff (isoType a) 4).mp (by omega)
    omega)
  refine List.ext_getElem (by rw [profile_length,hh]; rfl) fun i hi hi' => ?_
  rw [← layer_of_profile rfl i hi,layer]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by simp only [List.length_cons,List.length_nil] at hi'; omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · rw [weight_start,w1]; rfl
  · rw [w1,w2]; rfl
  · rw [w2,w3]; rfl
  · rw [w3,w4]; rfl
  · rw [w4,w5]; rfl

/-- Zahl der Faser aus der Liste der Typen. -/
theorem fiber_card (K : Core rs gs J m UP UB L e UA w1 w2) {n : ℕ} (h : ∃ l : List (Law 2048), l.length = n ∧ (∀ a ∈ l, Over rs (Carrier a)) ∧
    l.Pairwise (fun a b => ¬ Nonempty (Carrier a ≃* Carrier b)) ∧ ∀ a : Law 2048, Over rs (Carrier a) → ∃ b ∈ l, Nonempty (Carrier b ≃* Carrier a)) :
    Nat.card (Kern432.Fiber rs) = n := by
  rw [← card_types h]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun t => ?_)
  constructor
  · rintro ⟨_,a,h1,h2⟩; exact ⟨a,h1,h2⟩
  · rintro ⟨a,rfl,h2⟩; exact ⟨over_profile K h2,a,rfl,h2⟩

end Gruppen2048.Fifth.Sym
