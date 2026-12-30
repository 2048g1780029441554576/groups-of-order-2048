module

public import Gruppen2048.PcSpaceTopChart
public import Gruppen2048.PcSpaceTopCount

/-! Die Projektion auf die letzten k Koordinaten und ihr Kern. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

open Gruppen2048.PC.Plane

variable {e k n : ℕ} {m : List ℕ} {g : BasisChange (e+k)}

def topPart (e k : ℕ) : Vec (e+k) →ₗ[F] Vec k where
  toFun x i := x (Fin.natAdd e i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem topPart_surjective (e k : ℕ) : Function.Surjective (topPart e k) := by
  intro x
  refine ⟨joinVec (0 : Vec e) x, funext fun i => ?_⟩
  exact joinVec_right _ _ i

theorem topPart_unpack (e k x : ℕ) :
    topPart e k (unpack (e+k) x) = unpack k (x >>> e) := by
  funext i
  simp [topPart,unpack,Nat.testBit_shiftRight]

theorem topPart_low (e k : ℕ) (i : Fin e) :
    topPart e k (unit (Fin.castAdd k i)) = 0 := by
  funext j
  have hn : Fin.castAdd k i ≠ Fin.natAdd e j := fun h => by
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  simp [topPart,unit,hn]

theorem topPart_high (e k : ℕ) (i : Fin k) :
    topPart e k (unit (Fin.natAdd e i)) = unit i := by
  funext j
  simp [topPart,unit]

def quotientCols (e k : ℕ) (m : List ℕ) :=
  (List.range k).map (fun i => m[e+i]! >>> e)

theorem topPart_comm (hc : Encodes g m) (hs : topStable e m = true) (x : Vec (e+k)) :
    topPart e k (g x) = bitMap k (quotientCols e k m) (topPart e k x) := by
  suffices h : (topPart e k).comp g.toLinearMap = (bitMap k (quotientCols e k m)).comp (topPart e k) from
    LinearMap.congr_fun h x
  apply columns_ext
  intro j
  change topPart e k (g (unit j)) = bitMap k (quotientCols e k m) (topPart e k (unit j))
  rw [hc.2.2,topPart_unpack]
  cases j using Fin.addCases with
  | left i =>
    have hz : m[i.val]! >>> e = 0 := eq_of_beq
      (List.all_eq_true.mp hs i.val (List.mem_range.mpr i.isLt))
    rw [topPart_low, map_zero, Fin.val_castAdd, hz, unpack_zero]
  | right i =>
    rw [topPart_high, bitMap_unit, quotientCols,entry_map_range _ i]
    rfl


variable {ms gens : List (List ℕ)} {route : List (ℕ × ℕ)}

abbrev quotientAction (e k n : ℕ) (ms : List (List ℕ)) :=
  (rightGroup (family (e+k) n ms)).subtype

namespace RightTable

variable (h : RightTable (e+k) n ms gens route)

include h

theorem quotient_forward (hs : ms.all (topStable e) = true)
    (a : rightGroup (family (e+k) n ms)) (x : Vec (e+k)) (hx : x ∈ (topPart e k).ker) :
    a.val x ∈ (topPart e k).ker := by
  obtain ⟨i,hi⟩ := rightGroup_rep _ h.has_id a
  have he := encodes_matrix hi (h.line i)
  have hc := List.all_eq_true.mp hs _ (route_entry_mem (by rw [h.len]; exact i.isLt))
  rw [LinearMap.mem_ker,topPart_comm he hc, LinearMap.mem_ker.mp hx, map_zero]

theorem quotient_preserves (hs : ms.all (topStable e) = true) :
    Preserves (quotientAction e k n ms) (topPart e k).ker := by
  intro a x
  refine ⟨h.quotient_forward hs a x,fun hx => ?_⟩
  have hh := h.quotient_forward hs a⁻¹ (a.val x) hx
  exact (act_inv_act (quotientAction e k n ms) a x) ▸ hh

end RightTable

end Gruppen2048.Binary.Space

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

def quotientMasks (e k : ℕ) (bs : List ℕ) :=
  ((List.range (2^(e+k))).filter (fun a => a >>> e != 0)).map (applyBits bs)

theorem quotientMasks_mem {e k : ℕ} {bs : List ℕ} (hl : bs.length = e+k) (a : ℕ) :
    a ∈ quotientMasks e k bs ↔
      ∃ x : Vec (e+k), x ≠ 0 ∧ x ∉ (Space.topPart e k).ker ∧ encode bs x = a := by
  simp only [quotientMasks,List.mem_map,List.mem_filter,List.mem_range,bne_iff_ne]
  constructor
  · rintro ⟨i,⟨hi,hz⟩,rfl⟩
    have hi' : i >>> e < 2^k := by
      rw [Nat.shiftRight_eq_div_pow]
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos e)).mpr
      rw [← pow_add,Nat.add_comm k e]
      exact hi
    have ht : unpack (e+k) i ∉ (Space.topPart e k).ker := by
      rw [LinearMap.mem_ker,Space.topPart_unpack]
      intro h
      exact hz (Space.unpack_inj_bounded hi' (Nat.two_pow_pos k) (h.trans (unpack_zero k).symm))
    exact ⟨unpack (e+k) i, fun he => ht (he.symm ▸ (Space.topPart e k).ker.zero_mem),ht,encode_apply hl i⟩
  · rintro ⟨x,_,hx,rfl⟩
    obtain ⟨i,hi,rfl⟩ := exists_unpack_lt x
    refine ⟨i,⟨hi,fun h => hx ?_⟩,(encode_apply hl i).symm⟩
    rw [LinearMap.mem_ker,Space.topPart_unpack,h,unpack_zero]

theorem quotientChart_of_sort (bits : List ℕ) {e k m : ℕ} {bs vs : List ℕ}
    (hl : bs.length = e+k) (hb : ∀ a ∈ bs, a < 2 ^ m) (hr : bitRank bs = e+k)
    (hs : byBits bits (quotientMasks e k bs) = byBits bits vs) :
    GeneralChart (Space.topPart e k).ker bs vs := by
  refine ⟨hl, encode_injective hl hb hr, fun a => ?_⟩
  rw [← quotientMasks_mem (e := e) (k := k) hl,← mem_byBits a bits vs,← hs,mem_byBits]

end Gruppen2048.PC.Plane
