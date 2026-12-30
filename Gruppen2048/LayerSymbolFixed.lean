module

public import Gruppen2048.LayerMotionExplain

/-! Eine affine Permutation und eine ranggeprüfte Parametrisierung aller Fixpunkte. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Symbol

open Third Third.Pairing

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

open Fast Third.Support Third.Pairing.Fold


variable {n f : ℕ}

def linCols (n f : ℕ) (cs : List ℕ) : Vec f →ₗ[F] Vec n where
  toFun x := ∑ i : Fin f, x i • unpack n cs[i.val]!
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a x := by simp [mul_smul,Finset.smul_sum]

theorem lin_apply {cs : List ℕ} (hl : cs.length = f) (x : ℕ) :
    linCols n f cs (unpack f x) = unpack n (applyBits cs x) :=
  (unpack_applyBits hl x).symm

theorem lin_range {cs : List ℕ} (hl : cs.length = f) :
    LinearMap.range (linCols n f cs) = Eval.span n cs := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    change (∑ i : Fin f, x i • unpack n cs[i.val]!) ∈ _
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    apply Submodule.subset_span
    apply List.mem_map.mpr
    have hi : i.val < cs.length := hl.symm ▸ i.isLt
    exact ⟨_,List.getElem_mem hi,(congrArg (unpack n) (getElem!_pos cs _ hi)).symm⟩
  · apply Submodule.span_le.mpr
    intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hw
    refine ⟨unit ⟨i,hl ▸ hi⟩,?_⟩
    simp [linCols,unit,List.getElem?_eq_getElem hi]

structure Aff where
  base : ℕ
  cols : List ℕ
  start : ℕ
  axes : List ℕ
  diff : List ℕ

namespace Aff

variable (a : Aff)

def src (x : ℕ) := a.base ^^^ applyBits a.cols x
def fixed (x : ℕ) := a.start ^^^ applyBits a.axes x

def test (n f : ℕ) : Bool := decide (
  GoodMatrix n a.cols ∧ a.base < 2^n ∧ a.start < 2^n ∧ a.src a.start = a.start ∧
  a.axes.length = f ∧ (∀ t ∈ a.axes, t < 2^n ∧ applyBits a.cols t = t) ∧
  bitRank a.axes = f ∧ a.diff.length = n ∧ (∀ t ∈ a.diff, t < 2^n) ∧
  (∀ i : Fin n, a.diff[i.val]! = a.cols[i.val]! ^^^ 2^i.val) ∧ bitRank a.diff + f = n)

theorem cert (h : a.test n f = true) :
    ∃ (s : Bits n ≃ Bits n) (u : Bits f → Bits n),
      (∀ i, (s i).val = a.src i.val) ∧ (∀ j, (u j).val = a.fixed j.val) ∧
      Function.Injective u ∧ (∀ j, s (u j) = u j) ∧ ∀ i, s i = i → ∃ j, u j = i := by
  obtain ⟨hm,hb,ho,hs,hl,hc,hr,hd,ht,he,hk⟩ := of_decide_eq_true h
  obtain ⟨g,hg⟩ := exists_basis hm
  let L := g.toLinearMap - LinearMap.id
  let W := linCols n f a.axes
  have hw : LinearMap.range W = Eval.span n a.axes := lin_range hl
  have hw' : ∀ v ∈ a.axes, v < 2^n := fun v hv => (hc v hv).1
  have hrw : Module.finrank F (LinearMap.range W) = f := by
    rw [hw,← hr]
    exact (bitRank_eq n a.axes hw').symm
  have hin : Function.Injective W := by
    rw [← LinearMap.ker_eq_bot]
    apply Submodule.finrank_eq_zero.mp
    have hdim := LinearMap.finrank_range_add_finrank_ker W
    rw [hrw,Module.finrank_fin_fun] at hdim
    omega
  have hrL : bitRank a.diff = Module.finrank F (LinearMap.range L) := by
    refine bitRank_range hd ht (fun i => ?_)
    change g (unit i) - unit i = _
    rw [he,unpack_xor,pow_unit,hg.2.2,sub_eq_add_neg,neg_eq_of_add_eq_zero_left (twice _)]
  have heq : LinearMap.range W = LinearMap.ker L := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [hw]
      apply Submodule.span_le.mpr
      intro v hv
      obtain ⟨t,ht',rfl⟩ := List.mem_map.mp hv
      apply LinearMap.mem_ker.mpr
      change g (unpack n t) - unpack n t = 0
      rw [← hg.apply,(hc t ht').2,sub_self]
    · have hdim := LinearMap.finrank_range_add_finrank_ker L
      rw [← hrL,Module.finrank_fin_fun] at hdim
      omega
  let s : Bits n → Bits n := fun i =>
    ⟨a.src i.val,Nat.xor_lt_two_pow hb (applyBits_lt hm.2.1 _)⟩
  let u : Bits f → Bits n := fun i =>
    ⟨a.fixed i.val,Nat.xor_lt_two_pow ho (applyBits_lt hw' _)⟩
  have es (i) : Fast.decode n (s i) = unpack n a.base + g (Fast.decode n i) := by
    change unpack n (a.base ^^^ applyBits a.cols i.val) = _
    rw [unpack_xor,hg.apply]; rfl
  have eu (i) : Fast.decode n (u i) = unpack n a.start + W (Fast.decode f i) := by
    change unpack n (a.start ^^^ applyBits a.axes i.val) = _
    rw [unpack_xor,← lin_apply hl]; rfl
  have si : Function.Injective s := by
    intro i j hij
    have hh := congrArg (Fast.decode n) hij
    rw [es,es] at hh
    exact (Fast.decode n).injective (g.injective (add_left_cancel hh))
  have ee (i) : s i = i ↔ Fast.decode n i - unpack n a.start ∈ LinearMap.range W := by
    have hh := congrArg (unpack n) hs
    rw [src,unpack_xor,hg.apply] at hh
    rw [heq,LinearMap.mem_ker,← (Fast.decode n).injective.eq_iff,es]
    change _ ↔ g (Fast.decode n i - unpack n a.start) - (Fast.decode n i - unpack n a.start) = 0
    rw [map_sub]
    constructor
    · intro hi
      calc
        _ = (unpack n a.base + g (Fast.decode n i) - Fast.decode n i) -
            (unpack n a.base + g (unpack n a.start) - unpack n a.start) := by abel
        _ = _ := by rw [hi,hh,sub_self,sub_self,sub_self]
    · intro hi
      calc
        _ = Fast.decode n i + (g (Fast.decode n i) - g (unpack n a.start) -
          (Fast.decode n i - unpack n a.start)) := by
            conv => rhs; rhs; rhs; rhs; rw [← hh]
            abel
        _ = _ := by rw [hi,add_zero]
  refine ⟨Equiv.ofBijective s (⟨si,Finite.injective_iff_surjective.mp si⟩),u,
    fun _ => rfl,fun _ => rfl,?_,fun j => (ee _).mpr ?_,fun i hi => ?_⟩
  · intro i j hij
    have hh := congrArg (Fast.decode n) hij
    rw [eu,eu] at hh
    exact (Fast.decode f).injective (hin (add_left_cancel hh))
  · rw [eu,add_sub_cancel_left]
    exact ⟨_,rfl⟩
  · obtain ⟨w,hw⟩ := (ee i).mp hi
    obtain ⟨j,rfl⟩ := (Fast.decode f).surjective w
    refine ⟨j,(Fast.decode n).injective ?_⟩
    rw [eu,hw,add_sub_cancel]

#print axioms cert
end Aff
end Gruppen2048.Binary.Fourth.Layer.Symbol
