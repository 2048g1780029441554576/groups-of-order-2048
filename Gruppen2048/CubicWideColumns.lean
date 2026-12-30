module

public import Gruppen2048.CubicWideMotion

/-! Packed columns for the simultaneous action of the shears. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

open Pairing

variable {d e h m : ℕ} {ps : Places} {A : Datum d e h}
  {rs ss : List ℕ} {bs : List (List ℕ)}

def SolutionColumns (A : Datum d e h) (ss : List ℕ) (bs : List (List ℕ)) : Prop :=
  (∀ k : Fin e, A.S (unit k) = unpack h ss[k.val]!) ∧
  ∀ (l : Fin d) (k : Fin e), A.B (unit l) (unit k) = unpack h (bs[l.val]!)[k.val]!

def table (n r : ℕ) (f : ℕ → ℕ → ℕ) : List ℕ :=
  (List.range n).flatMap fun i => (List.range r).map (f i)

theorem table_vectors {n r : ℕ} (hp : GoodPlaces d m ps)
    (f : ℕ → ℕ → ℕ) (a : Fin n → Fin r → Forms d h)
    (ha : ∀ i j, codec hp h (a i j) = unpack (h*m) (f i.val j.val)) :
    vectors (codec hp h) (table n r f) =
      Set.range (fun p : Fin n × Fin r => a p.1 p.2) := by
  ext v
  constructor
  · rintro ⟨x,hx,hv⟩
    obtain ⟨i,hi,hy⟩ := List.mem_flatMap.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    refine ⟨(⟨i,List.mem_range.mp hi⟩,⟨j,List.mem_range.mp hj⟩),(codec hp h).injective ?_⟩
    exact (ha _ _).trans hv.symm
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨_,List.mem_flatMap.mpr ⟨i.val,List.mem_range.mpr i.isLt,
      List.mem_map.mpr ⟨j.val,List.mem_range.mpr j.isLt,rfl⟩⟩,ha i j⟩

def rowWords (e h m : ℕ) (rs : List ℕ) : List ℕ :=
  table e h fun k j => Fold.kron h m (2^j) rs[k]!

theorem rowWords_vectors (hp : GoodPlaces d m ps) (hr : SolveRows hp A.s rs) :
    vectors (codec hp h) (rowWords e h m rs) =
      Set.range (fun p : Fin e × Fin h => middleRow A p.1 p.2) := by
  apply table_vectors hp _ (middleRow A)
  intro k j
  apply codec_tensor hp _ _ (deltaWords_unpack_pow j).symm
  funext p
  rw [hr.2 k p]
  rfl

def monomialWord (h m : ℕ) (ps : Places) (i l v : ℕ) : ℕ :=
  Fold.kron h m v (productWord ps (2^i) (2^l))

theorem monomialWord_eq (hp : GoodPlaces d m ps) (i l : Fin d) (v : Vec h)
    {w : ℕ} (hw : v = unpack h w) :
    codec hp h (tensor v (monomial i l)) =
      unpack (h*m) (monomialWord h m ps i.val l.val w) := by
  unfold monomialWord
  apply codec_tensor hp _ _ hw
  rw [← covec_coord i,← covec_coord l,productWord_eq hp]
  rfl

def xorAll (d : ℕ) (f : ℕ → ℕ) : ℕ :=
  applyBits ((List.range d).map f) (2^d-1)

theorem xorAll_eq (n d : ℕ) (f : ℕ → ℕ) :
    unpack n (xorAll d f) = ∑ i : Fin d, unpack n (f i.val) := by
  rw [xorAll,unpack_applyBits (n := d) (by simp)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : i.val < (List.range d).length := by simp
  have he : unpack d (2^d-1) i = 1 := by simp [unpack]
  rw [he,one_smul,map_bang f hi]
  simp

def shearWord (d h m : ℕ) (ps : Places) (ss : List ℕ) (bs : List (List ℕ)) (i k : ℕ) : ℕ :=
  monomialWord h m ps i i ss[k]! ^^^
    xorAll d fun l => monomialWord h m ps i l (bs[l]!)[k]!

theorem shearWord_eq (hp : GoodPlaces d m ps) (hs : SolutionColumns A ss bs)
    (i : Fin d) (k : Fin e) :
    codec hp h (shear A i k) = unpack (h*m) (shearWord d h m ps ss bs i.val k.val) := by
  rw [shear,map_add,map_sum,shearWord,unpack_xor,xorAll_eq,monomialWord_eq hp i i _ (hs.1 k)]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun l _ => monomialWord_eq hp i l _ (hs.2 l k))

def motions (d e h m : ℕ) (ps : Places) (rs ss : List ℕ) (bs : List (List ℕ)) : List ℕ :=
  rowWords e h m rs ++ table d e (shearWord d h m ps ss bs)

theorem motions_span (hp : GoodPlaces d m ps) (hr : SolveRows hp A.s rs)
    (hs : SolutionColumns A ss bs) :
    Submodule.span F (vectors (codec hp h) (motions d e h m ps rs ss bs)) = movement A := by
  rw [motions,vectors_append,rowWords_vectors (A := A) hp hr,
    table_vectors hp _ (shear A) (shearWord_eq hp hs),movement_span]

#print axioms motions_span

end Gruppen2048.Binary.Third.Wide
