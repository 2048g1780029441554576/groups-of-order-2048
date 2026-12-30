module

public import Gruppen2048.QuarticFlatJointSieve
public import Gruppen2048.CubicFoldKron

/-! A complete list of candidate bit masks for subspaces of the radical. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Third.Pairing Incidence

variable {k : ℕ} {K : BasisChange k} {as : List ℕ}

noncomputable def maskOf (P : Kernel k) : ℕ := by
  classical
  exact pack (fun i => decide (unpack k i ∈ P)) (List.range (2^k))

def contains (k p x : ℕ) := p.testBit (x % 2^k)

def subMasks (k : ℕ) :=
  (List.range (2^(2^k))).filter fun p => p.testBit 0 && (List.range (2^k)).all fun x =>
    !p.testBit x || (List.range x).all fun y => !p.testBit y || p.testBit (x ^^^ y)

def stableMask (k : ℕ) (as : List ℕ) (p : ℕ) :=
  (List.range (2^k)).all fun x => !p.testBit x || contains k p (applyBits as x)

def nested (k p t : ℕ) :=
  (List.range (2^k)).all fun x => !p.testBit x || t.testBit x

def maskSize (k p : ℕ) := ((List.range (2^k)).map fun x => if p.testBit x then 1 else 0).sum

theorem mask_mem (P : Kernel k) {x : ℕ} (hx : x < 2^k) :
    (maskOf P).testBit x = true ↔ unpack k x ∈ P := by
  classical
  have hh : x < (List.range (2^k)).length := by simpa using hx
  rw [maskOf,pack_bit _ hh,getElem!_pos _ x hh,List.getElem_range,decide_eq_true_iff]

theorem contains_mem (P : Kernel k) (x : ℕ) :
    contains k (maskOf P) x = true ↔ unpack k x ∈ P := by
  rw [contains,mask_mem P (Nat.mod_lt _ (Nat.two_pow_pos k)),funext (unpack_mod_two_pow k x)]

theorem mask_list (P : Kernel k) : maskOf P ∈ subMasks k := by
  classical
  rw [subMasks,List.mem_filter,List.mem_range,Bool.and_eq_true]
  refine ⟨?_,(mask_mem P (Nat.two_pow_pos k)).mpr (by rw [unpack_zero]; exact P.zero_mem),?_⟩
  · have h := pack_bound (fun i => decide (unpack k i ∈ P)) (List.range (2^k))
    rw [List.length_range] at h
    exact h
  refine List.all_eq_true.mpr fun x hx => ?_
  have h1 := List.mem_range.mp hx
  by_cases h : (maskOf P).testBit x = true
  · rw [h,Bool.not_true,Bool.false_or]
    refine List.all_eq_true.mpr fun y hy => ?_
    have h2 := (List.mem_range.mp hy).trans h1
    by_cases h' : (maskOf P).testBit y = true
    · rw [h',Bool.not_true,Bool.false_or,mask_mem P (Nat.xor_lt_two_pow h1 h2),unpack_xor]
      exact P.add_mem ((mask_mem P h1).mp h) ((mask_mem P h2).mp h')
    simp [h']
  simp [h]

theorem stable_mask (ha : Encodes (Code.dual K) as) {P : Kernel k}
    (h : ∀ z ∈ P, Code.dual K z ∈ P) : stableMask k as (maskOf P) = true := by
  refine List.all_eq_true.mpr fun x hx => ?_
  by_cases e : (maskOf P).testBit x = true
  · rw [e,Bool.not_true,Bool.false_or,contains_mem,ha.apply]
    exact h _ ((mask_mem P (List.mem_range.mp hx)).mp e)
  simp [e]

theorem nested_mask {P T : Kernel k} (h : P ≤ T) : nested k (maskOf P) (maskOf T) = true := by
  refine List.all_eq_true.mpr fun x hx => ?_
  by_cases e : (maskOf P).testBit x = true
  · have h1 := List.mem_range.mp hx
    rw [e,Bool.not_true,Bool.false_or,mask_mem T h1]
    exact h ((mask_mem P h1).mp e)
  simp [e]

theorem mask_size (P : Kernel k) : maskSize k (maskOf P) = Nat.card P := by
  have he := tally_indicator (fun v => v ∈ P) (fun _ => 1)
  rw [tally_const,mul_one] at he
  rw [← he,tally,Subsingleton.elim (Fintype.ofFinite (Vec k)) (inferInstance : Fintype (Vec k)),
    unpack_sum,maskSize]
  apply congrArg List.sum
  refine List.map_congr_left fun x hx => ?_
  by_cases h : unpack k x ∈ P
  · rw [yes h,ite_eq_left ((mask_mem P (List.mem_range.mp hx)).mpr h)]
  rw [no h,ite_eq_right (mt (mask_mem P (List.mem_range.mp hx)).mp h)]

theorem mask_bot (P : Kernel k) : maskSize k (maskOf P) = 1 ↔ P = ⊥ := by
  rw [mask_size,Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨hs,_⟩
    exact eq_bot_iff.mpr fun v hv => show v = 0 from congrArg Subtype.val (hs.elim ⟨v,hv⟩ 0)
  rintro rfl
  exact ⟨inferInstance,inferInstance⟩

end Gruppen2048.Binary.Fourth.Flat.Joint
