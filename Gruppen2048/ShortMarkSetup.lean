module
public import Gruppen2048.ShortMarkFit
public import Gruppen2048.ShortNextCertBridge

/-! Die Größen der Schichten liefern die umgekehrten Inklusionen. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortMark
open PC ShortNextForms LastPair ThirdSingle Chain
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
variable {Q : Type} [Group Q] {rs : Code} {xs : List Q} {π : Q →* TopV}

theorem size_last [Finite Q] (hp : PC.Presents rs xs) (k : ℕ) (hk : k ≤ rs.length) :
    Nat.card (lastGens xs k) ≤ 2^(rs.length-k) := by
  let f : Fin (2^(rs.length-k)) → lastGens xs k :=
    fun a => ⟨PC.word xs (2^k*a.val),last_word xs k (by rw [Relations.length hp.rels]; exact hk) (by simp)⟩
  have he : Function.Surjective f := by
    rintro ⟨x,hx⟩
    obtain ⟨n,hn,hd,rfl⟩ := last_code hp k hk hx
    have hu : n / 2^k < 2^(rs.length-k) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← pow_add,Nat.sub_add_cancel hk]
      exact hn
    refine ⟨⟨_,hu⟩,Subtype.ext ?_⟩
    change PC.word xs (2^k*(n/2^k)) = _
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)]
  simpa only [Nat.card_fin] using Nat.card_le_card_of_surjective f he

structure Ready (rs : Code) (xs : List Q) (π : Q →* TopV) : Prop where
  shape : HasShape Q [3,3,2]
  pres : PC.Presents rs xs
  bound : Bounded rs
  len : rs.length = 8
  dirs_eq : xs.map π = dirs
  size : (relators rs xs).length = 36
  one : series Q 1 = lastGens xs 3
  base : ShortNextRank.Base xs (last xs [6,7])

theorem ready (hq : HasShape Q [3,3,2]) (hp : PC.Presents rs xs)
    (hb : Bounded rs) (hl : rs.length = 8) (hr : Relations rs dirs)
    (hc : (relators rs (List.replicate 8 (1 : Multiplicative ℤ))).length = 36)
    (h01 : sinks rs 0 3) (h12 : sinks rs 3 6) : ∃ π, Ready rs xs π := by
  let : Finite Q := hp.finite
  have h8 : xs.length = 8 := (Relations.length hp.rels).trans hl
  have h1 : series Q 1 = lastGens xs 3 := by
    apply Subgroup.eq_of_le_of_card_ge (series_upper hp (j := 0) (k := 0) (l := 3)
      (by omega) (by omega) (last_zero hp).symm h01)
    rw [hq]
    exact (size_last hp 3 (by omega)).trans (by rw [hl]; exact le_rfl)
  have h2 : series Q 2 = lastGens xs 6 := by
    apply Subgroup.eq_of_le_of_card_ge (series_upper hp (j := 1) (k := 3) (l := 6)
      (by omega) (by omega) h1 h12)
    rw [hq]
    exact (size_last hp 6 (by omega)).trans (by rw [hl]; exact le_rfl)
  refine ⟨hp.lift hr,hq,hp,hb,hl,hp.map_lift hr,?_,h1,?_,?_,?_⟩
  · rw [relators_length rs xs (List.replicate 8 (1 : Multiplicative ℤ)) (by simp [h8])]
    exact hc
  · have ht := last_zero hp
    rwa [lastGens,List.drop_zero] at ht
  · have hx : xs = [1,2,4,8,16,32,64,128].map (PC.word xs) := by
      have := Full.idE_word hp
      rw [hl] at this
      exact this.symm
    rw [h2,lastGens]
    conv_lhs => rw [hx]
    rfl
  · exact Subgroup.card_eq_one.mp (hq 3)

#print axioms ready
end Gruppen2048.Fifth.ShortMark
