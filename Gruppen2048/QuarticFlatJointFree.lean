module

public import Gruppen2048.QuarticFlatJointPile
public import Gruppen2048.QuarticFlatJointUnit

/-! The packed joint column associated with a single coefficient of a free row. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Third.Pairing Incidence

variable {d m k b r : ℕ} {ps : Places} {ts : List Test}
    {g : BasisChange d} {C : Covec d} {X : Floor d r} {K : BasisChange k} {M : Marks d k}
    {t : Term k}
    {fs as us zs ns bs : List ℕ} {x c : ℕ}

structure Spell (hp : GoodPlaces d m ps) (g : BasisChange d) (C : Covec d)
    (X : Floor d r) (K : BasisChange k) (M : Marks d k)
    (fs as us zs ns : List ℕ) (c : ℕ) : Prop where
  moved : Represents (coeffCodec hp) (changeCoeffs g 1) fs
  action : Encodes (Code.dual K) as
  marks : ∀ j : Fin k, unpack (d+1) us[j.val]! = targetMap d (M (unit j))
  lower : Span (coeffCodec hp) X.val zs
  slack : Span (coeffCodec hp) (supportSpace g C M) ns
  char : unpack (d+1) c = targetMap d (C,0)

structure TermWords (t : Term k) (bs : List ℕ) (x : ℕ) : Prop where
  len : bs.length = t.rows.length
  rows : ∀ i : Fin t.rows.length, unpack k bs[i.val]! = t.rows.get i
  point : unpack k x = t.x

variable {hp : GoodPlaces d m ps}

theorem Spell.free (h : Spell hp g C X K M fs as us zs ns c) (ht : TermWords t bs x)
    (ts : List Test) (j : Fin k) (p : Fin m) :
    unpack (width m t.rows.length k ts.length)
      (freeWord d m k t.rows.length ps ts fs as us bs x j.val p.val) =
    encodeOut hp ts k t.rows.length (matrix g C X K M t (0,0,0,0,0,spoke j (basisCol hp p))) := by
  let q := basisCol hp p
  let Q := spoke j q
  have he : matrix g C X K M t (0,0,0,0,0,Q) = (Q t.x,(fun i => Q (t.rows.get i)),
      (fun i => defect g K Q (unit i)),Incidence.shift g (Q (squareVec M)),lawMap d (markArray M Q)) := by
    simp [matrix]
  unfold freeWord
  rw [he]
  apply combine_eq hp ts
  · rw [← ht.point]
    exact spoke_eval hp j p x
  · exact repeatWord_eq hp bs j ht.len ht.rows (basis_unpack hp p)
  · have ha (i : Fin k) : unpack k as[i.val]! = Code.dual K (unit i) := (h.action.2.2 i).symm
    rw [unpack_xor,repeatWord_eq hp as j h.action.1 ha (basis_unpack hp p),
      pile_one hp j (h.moved.2.2 p) (h.moved.2.1 _
        (by rw [getElem!_pos fs p.val (by rw [h.moved.1]; exact p.isLt)]; exact List.getElem_mem _)),
      ← map_add]
    apply congrArg (pile hp k)
    exact funext fun i => (spoke_delta g K j i q).symm
  · exact spoke_lift hp j p (h.marks j) (h.moved.2.2 p)
  · dsimp only [Q]
    rw [mark_spoke]
    exact basis_test hp p ts (h.marks j)

end Gruppen2048.Binary.Fourth.Flat.Joint
