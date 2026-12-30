module

public import Gruppen2048.LayerMotionOrder
public import Gruppen2048.LayerMotionJ

/-! Einmaliger Rangtest für die Projektion, danach genügt eine Matrixanwendung pro Belegung. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Fast

open Third Third.Pairing

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

open Packed Third.Support

variable {m : ℕ} {G : Grid d k m} {K : Submodule F (Space d k)} {xs ts : List ℕ}

def cutTest (m n : ℕ) (xs ts : List ℕ) : Bool := decide (
  (∀ w ∈ xs, w < 2^m) ∧ n + bitRank xs = m ∧ ts.length = m ∧
  (∀ w ∈ ts, w < 2^m) ∧ bitRank ts = n ∧ (∀ w ∈ xs, applyBits ts w = 0))

structure Cut (G : Grid d k m) (K : Submodule F (Space d k)) (n : ℕ) (ts : List ℕ) : Prop where
  dim : Module.finrank F (Space d k ⧸ K) = n
  member : ∀ p y, G.flat p = unpack m y → (p ∈ K ↔ applyBits ts y % 2^m = 0)

theorem project {n : ℕ} (hg : G.Cert K xs) (hc : cutTest m n xs ts = true) : Cut G K n ts := by
  obtain ⟨hb,hd,hl,ht,hk,hz⟩ := of_decide_eq_true hc
  have he : Table1 (bitMap m ts) ts := ⟨hl,bitMap_unit⟩
  have hK : Eval.span m xs = LinearMap.ker (bitMap m ts) := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · apply Submodule.span_le.mpr
      intro v hv
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
      apply LinearMap.mem_ker.mpr
      rw [← he.apply,hz w hw,unpack_zero]
    · have hh := LinearMap.finrank_range_add_finrank_ker (bitMap m ts)
      rw [← bitRank_range hl ht he.eq,Module.finrank_fin_fun,hk] at hh
      have hs : Module.finrank F (Eval.span m xs) = bitRank xs := (bitRank_eq m xs hb).symm
      rw [hs]
      omega
  refine ⟨hg.dim hb hd,fun p y hp => ?_⟩
  rw [← zeros,he.apply,← LinearMap.mem_ker,← hK,← hg,← hp]
  exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨q,hq,h⟩ => G.inj h ▸ hq⟩

#print axioms project

end Gruppen2048.Binary.Fourth.Layer.Fast
