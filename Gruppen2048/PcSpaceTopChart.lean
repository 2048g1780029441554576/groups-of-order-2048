module

public import Gruppen2048.PcSpaceGeneralCert
public import Gruppen2048.PcVectorCover

/-! Maskenkarten eines Quotienten der Dimension drei. -/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

def topMasks (e : ℕ) (bs : List ℕ) :=
  ((List.range (2^(e+3))).filter (fun a => a >>> e != 0)).map (applyBits bs)

theorem topMasks_mem {e : ℕ} {bs : List ℕ} (hl : bs.length = e+3) (a : ℕ) :
    a ∈ topMasks e bs ↔
      ∃ x : Vec (e+3), x ≠ 0 ∧ x ∉ (Space.topThree e).ker ∧ encode bs x = a := by
  simp only [topMasks,List.mem_map,List.mem_filter,List.mem_range,bne_iff_ne]
  constructor
  · rintro ⟨i,⟨hi,hz⟩,rfl⟩
    have hi' : i >>> e < 2^3 := by
      rw [Nat.shiftRight_eq_div_pow]
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos e)).mpr
      rw [← pow_add,Nat.add_comm 3 e]
      exact hi
    have ht : unpack (e+3) i ∉ (Space.topThree e).ker := by
      rw [LinearMap.mem_ker,Space.topThree_unpack]
      intro h
      exact hz (Space.unpack_inj_bounded hi' (Nat.two_pow_pos 3) (h.trans (unpack_zero 3).symm))
    exact ⟨unpack (e+3) i, fun he => ht (he.symm ▸ (Space.topThree e).ker.zero_mem),ht,encode_apply hl i⟩
  · rintro ⟨x,_,hx,rfl⟩
    obtain ⟨i,hi,rfl⟩ := exists_unpack_lt x
    refine ⟨i,⟨hi,fun h => hx ?_⟩,(encode_apply hl i).symm⟩
    rw [LinearMap.mem_ker,Space.topThree_unpack,h,unpack_zero]

theorem topChart_of_sort (bits : List ℕ) {e m : ℕ} {bs vs : List ℕ}
    (hl : bs.length = e+3) (hb : ∀ a ∈ bs, a < 2 ^ m) (hr : bitRank bs = e+3)
    (hs : byBits bits (topMasks e bs) = byBits bits vs) :
    GeneralChart (Space.topThree e).ker bs vs := by
  refine ⟨hl, encode_injective hl hb hr, fun a => ?_⟩
  rw [← topMasks_mem hl,← mem_byBits a bits vs,← hs,mem_byBits]

end Gruppen2048.PC.Plane
