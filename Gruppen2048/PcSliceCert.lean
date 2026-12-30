module

public import Gruppen2048.PcFrameCount
public import Gruppen2048.PcVectorFix
public import Gruppen2048.PcGrowthCols
public import Gruppen2048.PcFramePerm
public import Gruppen2048.PcFrameRoute
public import Gruppen2048.PcSliceSame

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary Mark

variable {d n : ℕ} {ms : List (List ℕ)} {p bs : List ℕ} {rs : Code} {i : Fin d}

/-- Die Wachstumsschranke ist durch eine einzige Koordinate gegeben. -/
structure SliceData (rs : Code) (bs : List ℕ) {d : ℕ} (i : Fin d) : Prop where
  len : bs.length = d
  normal : normalBits rs = combos bs
  inj : Function.Injective (encode (d := d) bs)
  grow : ∀ x : Vec d, growsFast rs (encode bs x) = true ↔ x i ≠ 0

theorem SliceData.of_cols {m : ℕ} (hr : Realizes rs) (hb : Bounded rs)
    (hl : bs.length = d) (he : normalCols rs = bs)
    (hw : ∀ x ∈ bs, x < 2 ^ m) (hk : bitRank bs = d)
    (hu : bs[i.val]! &&& growthMask rs ≠ 0)
    (hz : ∀ j : Fin d, j ≠ i → bs[j.val]! &&& growthMask rs = 0) :
    SliceData rs bs i :=
  ⟨hl, by rw [normalCols_eq hr hb,he], encode_injective hl hw hk, encode_growth hl hu hz⟩

theorem SliceData.mem (hc : SliceData rs bs i) (x : Vec d) (hx : x i ≠ 0) :
    encode bs x ∈ viable rs growsFast := by
  rw [viable, List.mem_filter, hc.normal, mem_combos_iff_encode hc.len, hc.grow]
  exact ⟨⟨x,rfl⟩,hx⟩

theorem SliceData.covers (hc : SliceData rs bs i) (a : ℕ) (ha : a ∈ viable rs growsFast) :
    ∃ x : Vec d, x i ≠ 0 ∧ encode bs x = a := by
  rw [viable, List.mem_filter, hc.normal, mem_combos_iff_encode hc.len] at ha
  obtain ⟨⟨x,rfl⟩,ht⟩ := ha
  exact ⟨x,(hc.grow x).mp ht,rfl⟩

theorem SliceData.normal_mem (hc : SliceData rs bs i) (b : ℕ) (hm : b ∈ bs) :
    b ∈ normalBits rs := by
  rw [hc.normal]
  exact List.mem_of_mem_tail (basis_mem_tail_combos hm)

/-- Ein simultaner Erzeugerwechsel legt beide Isomorphierichtungen fest. -/
theorem SliceData.move (hc : SliceData rs bs i) {cs g pre ws : List ℕ}
    (hr : Realizes rs) (hb : Bounded rs) (hi : Function.Injective (bitMap d cs))
    (hg : quickMap rs rs g pre = true)
    (ha : packedCheck rs g ws (unitPairs d bs cs) = true) :
    Step rs bs g (bitMap d cs) ∧ FixesCodes rs bs (bitMap d cs) :=
  ⟨Step.of_packed hi hc.len (Nat.zero_lt_of_lt i.isLt) hb hc.normal_mem hg ha,
   FixesCodes.of_packed hr hb hc.len (Nat.zero_lt_of_lt i.isLt) hc.normal_mem hg ha⟩

end Gruppen2048.PC.Plane
