module

public import Gruppen2048.QuarticFlatJointLabelCodec

/-! The projected tensor action on marks, as a list of packed columns. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Incidence

variable {d r k : ℕ} {g P : BasisChange d} {C C' : Covec d} {X X' : Floor d r}
    {K K' B : BasisChange k} {M M' : Marks d k} {Q Q' : Rows d k}

open Third.Pairing

variable {i : Fin d} {z : ℕ} {gs as : List ℕ}

def trimWord (c i x : ℕ) := if x.testBit i then x ^^^ c else x

def onMark (d c i : ℕ) (gs : List ℕ) (x : ℕ) := trimWord c i (actTarget d gs x)

def rollCol (d k c i : ℕ) (gs as : List ℕ) (z : ℕ) :=
  kron k (d+1) as[z / (d+1)]! (onMark d c i gs (2^(z % (d+1))))

def rollCols (d k c i : ℕ) (gs as : List ℕ) :=
  (List.range (k*(d+1))).map (rollCol d k c i gs as)

theorem trimWord_eq (C : Covec d) (i : Fin d) {u : Third.Target d}
    (hu : unpack (d+1) z = targetMap d u) :
    unpack (d+1) (trimWord (covecCode C) i.val z) = targetMap d (trimMap C (unit i) u) := by
  change _ = targetMap d (u - u.1 (unit i) • (C,0))
  rw [← low_bit hu i,trimWord,scalarBit]
  split
  · rw [one_smul,unpack_xor,hu,char_unpack,deltaWords_sub_eq_add,map_add]
  rw [zero_smul,sub_zero,hu]

noncomputable def rod (j : Fin k) (p : Fin (d+1)) : Marks d k :=
  (coordForm j).smulRight ((targetCodec d).symm (unit p))

theorem rod_unit (j : Fin k) (p : Fin (d+1)) :
    (markCodec d k).symm (unit (finProdFinEquiv (j,p))) = rod j p := by
  apply (markCodec d k).injective
  rw [LinearEquiv.apply_symm_apply]
  funext z
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective z
  rw [mark_coord,rod,LinearMap.smulRight_apply,map_smul,Pi.smul_apply,smul_eq_mul]
  have h : targetMap d ((targetCodec d).symm (unit p)) = unit p :=
    (targetCodec d).apply_symm_apply _
  rw [h]
  change _ = unit a j * _
  by_cases h1 : j = a <;> by_cases h2 : p = b <;> simp [unit,h1,h2,eq_comm]

theorem roll_rod (C : Covec d) (i : Fin d) (P : BasisChange d) (B : BasisChange k)
    (j a : Fin k) (p : Fin (d+1)) :
    roll C (unit i) P B (rod j p) (unit a) =
      (Code.dual B (unit j) a) • trimMap C (unit i) (pullPair P ((targetCodec d).symm (unit p))) := by
  have he : Code.dual B (unit j) a = coordForm j (B.symm (unit a)) := by
    have hh := dual_value B (unit j) (unit a)
    rw [dual_unit,dual_swap,dual_unit] at hh
    exact hh
  change trimMap C (unit i) (changeMark P B (rod j p) (unit a)) = _
  rw [changeMark_eq,rod,LinearMap.smulRight_apply,map_smul,map_smul,he]

theorem roll_cols (C : Covec d) (i : Fin d) (hp : DualColumns P gs)
    (hb : Encodes (Code.dual B) as) :
    Cols (V := Marks d k) (W := Marks d k) (markCodec d k) (markCodec d k) (roll C (unit i) P B)
      (rollCols d k (covecCode C) i.val gs as) := by
  refine ⟨by simp [rollCols],?_,fun z => ?_⟩
  · intro y hy
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hy
    exact kron_bound _ _ _ _
  rw [rollCols,map_bang _ (show z.val < (List.range (k*(d+1))).length by simp),
    show (List.range (k*(d+1)))[z.val]! = z.val by simp]
  change _ = unpack _ (kron k (d+1) as[(finProdFinEquiv.symm z).1.val]!
    (onMark d (covecCode C) i.val gs (2^(finProdFinEquiv.symm z).2.val)))
  obtain ⟨⟨j,p⟩,rfl⟩ := finProdFinEquiv.surjective z
  rw [Equiv.symm_apply_apply,rod_unit]
  funext l
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective l
  have hu : unpack (d+1) (2^p.val) = targetMap d ((targetCodec d).symm (unit p)) :=
    (deltaWords_unpack_pow p).trans ((targetCodec d).apply_symm_apply _).symm
  rw [mark_coord,roll_rod,map_smul,Pi.smul_apply,smul_eq_mul,unpack_kron,hb.2.2,onMark,
    trimWord_eq C i (actTarget_ok hp hu)]

end Gruppen2048.Binary.Fourth.Flat.Joint
