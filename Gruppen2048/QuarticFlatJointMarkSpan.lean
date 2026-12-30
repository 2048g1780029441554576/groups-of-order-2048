module

public import Gruppen2048.QuarticFlatJointSupport
public import Gruppen2048.QuarticFlatJointEffective

/-! Packed support columns for each mark and for their sum. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Third.Pairing Incidence

variable {d m k b r : ℕ} {ps : Places} {ts : List Test}
    {g : BasisChange d} {C : Covec d} {X : Floor d r} {K : BasisChange k} {M : Marks d k}
    {t : Term k}
    {fs as us zs ns bs : List ℕ} {x c : ℕ}

open Third.Plane

variable {hp : GoodPlaces d m ps} {gs js : List ℕ}

theorem char_unpack (C : Covec d) : unpack (d+1) (covecCode C) = targetMap d (C,0) := by
  funext i
  cases i using Fin.lastCases with
  | last =>
    rw [targetMap_hi]
    change (if (covecCode C).testBit d then (1 : F) else 0) = 0
    simp [Nat.testBit_lt_two_pow (covec_bound C)]
  | cast i =>
    rw [targetMap_lo]
    exact covec_unpack C i

theorem single_span (hp : GoodPlaces d m ps) {u : Third.Target d}
    (hu : unpack (d+1) x = targetMap d u) :
    Span (coeffCodec hp) (single u) (forMark d ps x) := by
  have he : x % 2^d = covecCode u.1 := by
    refine unpack_inj (Nat.mod_lt _ (Nat.two_pow_pos d)) (covec_bound _) (funext fun i => ?_)
    rw [unpack_mod_two_pow,covec_unpack]
    exact low_bit hu i
  obtain ⟨l,s⟩ := u
  have hs : scalarBit (x.testBit d) = s := high_bit hu
  rw [forMark,he,single,← hs]
  cases h : x.testBit d
  · rw [show scalarBit false = 0 from rfl,support_zero,pureLinear_range]
    exact (product_cols hp l).span
  rw [show scalarBit true = 1 from rfl,support_one]
  exact ⟨supportWords_bound hp _,supportWords_span hp l⟩

theorem mark_span (hp : GoodPlaces d m ps) (hl : us.length = k)
    (hu : ∀ i : Fin k, unpack (d+1) us[i.val]! = targetMap d (M (unit i))) :
    Span (coeffCodec hp) (⨆ i : Fin k, single (M (unit i))) (us.flatMap (forMark d ps)) := by
  have hs (i : Fin k) := single_span hp (hu i)
  have he {w} (hw : w ∈ us) : ∃ i : Fin k, us[i.val]! = w := by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hw
    exact ⟨⟨i,hl ▸ hi⟩,getElem!_pos us i hi⟩
  constructor
  · intro y hy
    obtain ⟨w,hw,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨i,rfl⟩ := he hw
    exact (hs i).bound _ hy
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨y,hy,hv⟩
    obtain ⟨w,hw,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨i,rfl⟩ := he hw
    apply (le_iSup (fun j => single (M (unit j))) i : single (M (unit i)) ≤ _)
    rw [← (hs i).eq]
    exact Submodule.subset_span ⟨_,hy,hv⟩
  apply iSup_le
  intro i
  rw [← (hs i).eq]
  apply Submodule.span_mono
  rintro v ⟨y,hy,hv⟩
  have hi : i.val < us.length := by rw [hl]; exact i.isLt
  have hm : us[i.val]! ∈ us := by rw [getElem!_pos us i.val hi]; exact List.getElem_mem _
  exact ⟨_,List.mem_flatMap.mpr ⟨_,hm,hy⟩,hv⟩

theorem spell (hp : GoodPlaces d m ps) (hg : DualColumns g gs) (hc : C ≠ 0)
    (ha : Encodes (Code.dual K) as) (hl : us.length = k)
    (hu : ∀ i : Fin k, unpack (d+1) us[i.val]! = targetMap d (M (unit i)))
    (hj : Span (coeffCodec hp) X.val (js.map (productWord ps (covecCode C)))) :
    Spell hp g C X K M (coeffWords ps gs) as us (js.map (productWord ps (covecCode C)))
      (forSupport d m ps gs (covecCode C) us) (covecCode C) := by
  refine ⟨coeffWords_ok hp hg,ha,hu,hj,?_,char_unpack C⟩
  rw [supportSpace,slack_eq hc]
  exact (shift_cols hp hg).span.append ((product_cols hp C).span.append (mark_span hp hl hu))

end Gruppen2048.Binary.Fourth.Flat.Joint
