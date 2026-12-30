module

public import Gruppen2048.LayerMotionBank
public import Gruppen2048.LayerWordSpan

/-! Aus den Erzeugertests am Ursprung folgen die Restscherungen aller unteren Zellen. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Fast

open Third Third.Pairing

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

open Third.Support Start Probe

variable {n l m s t : ℕ} {M : Mat} {B : Bank n} {seed : Seed r}
  {v : Vec n → Sheet r} {g : Layout d} {b : Shift}

theorem rest_one (hg : B.Good seed v)
    (hf : Fits M (1 : First d) (1 : First e) (1 : First h) (MulEquiv.refl (V k)))
    (he : B.restChecks g M e h b = true) (u : Params d e h k)
    (ha : ∀ i j, u.1 (unit i) j = unpack e b.a[i.val]! j)
    (hb : ∀ (i : Fin (2^e)) j, unpack h (b.lW e i.val).1 j = u.2.1 (unpack e i.val) j) :
    seed.start.Offset 0 u.1 u.2.1 (upper k g b.q) := by
  simp only [Bank.restChecks,Bool.and_eq_true] at he
  have hx (i) : midMove A.s u.1 (genH A.s i) =
      (unpack e b.a[i.val]!, (1 : First d) (unit i)) := by
    change ((0 : Vec e) + u.1 (unit i),unit i) = _
    rw [zero_add,funext (ha i)]
    rfl
  obtain ⟨c,hm,_,hz,hu,hj⟩ := Shift.realize hg.deck hf he.1 (j:=midMove A.s u.1)
    (fun _ => rfl) (midMove_fst _ _) hx (fun _ _ => rfl)
  obtain ⟨f,hw,hr⟩ := Shift.passed g hg.deck hm hg.base hg.base seed.legal seed.legal he.2
  refine seed.origin hj hz hu (fun x => ?_) hr
  obtain ⟨i,rfl⟩ := (unpack_bijective e).2 x
  rw [hw,b.wmap]
  exact funext (hb i)

namespace Table

variable {cs : Fin n → Column d e h k} {us : Fin l → Params d e h k}
    (a : BasisTest r (frees cs) (combine us) s t)

def lowerLin (a : BasisTest r (frees cs) (combine us) s t) : Vec n →ₗ[F] Lower r :=
  (frees cs).codRestrict _ a.lower

def restLin (a : BasisTest r (frees cs) (combine us) s t) : Vec l →ₗ[F] Rest r :=
  (combine us).codRestrict _ a.rest

def slopePiece (c : Column d e h k) (p : Params d e h k) (v : Vec d) :=
  c.sq (p.1 v) + c.ac v (p.1 v) + p.2.2 (Sparse.ev c.rows v v)

def entry (c : Column d e h k) (p : Params d e h k) (z : Pair d) :=
  let v := unit z.val.1
  let w := unit z.val.2
  if z.val.1 = z.val.2 then slopePiece c p v
  else slopePiece c p (v+w) - slopePiece c p v - slopePiece c p w

include a in
theorem entry_eq (i : Fin n) (j : Fin l) (z : Pair d) :
    slope (a.lowerAt (unit i)) (us j).1 (us j).2.2 z = entry (cs i) (us j) z := by
  have he (v) : slopeAt (a.lowerAt (unit i)) (us j).1 (us j).2.2 v = slopePiece (cs i) (us j) v := by
    simp only [slopeAt,BasisTest.lowerAt,frees,combine_unit,diag,Column.eval]
    rfl
  simp only [slope,columns,pol,he,entry]

variable (o : Start r) (G : Packed.Grid d k m)
    (q : Fin l → Pair d → Vec k) (sl : Fin l → List ℕ)

def tags (q0 : Fin l → ℕ) (sl : Fin l → List ℕ) (x : ℕ) :=
  List.ofFn fun j => q0 j ^^^ applyBits (sl j) x

include a in
theorem slope_flat (hl : ∀ j, (sl j).length = n)
    (he : ∀ j (i : Fin n) z, entry (cs i) (us j) (G.slot z).1 (G.slot z).2 =
      unpack m (sl j)[i.val]! z)
    (x : ℕ) (j : Fin l) :
    G.flat (slope (a.lowerAt (unpack n x)) (us j).1 (us j).2.2) = unpack m (applyBits (sl j) x) := by
  let F' := G.flat.comp ((slopeMap (a.restAt (unit j))).comp (lowerLin a))
  have hh (i : Fin n) : F' (unit i) = unpack m (sl j)[i.val]! := by
    change G.flat (slope (a.lowerAt (unit i)) (combine us (unit j)).1
      (combine us (unit j)).2.2) = _
    rw [combine_unit]
    exact funext fun z => (congrFun (entry_eq a i j (G.slot z).1) (G.slot z).2).trans (he j i z)
  have h := (Table1.apply (S:=F') (ss:=sl j) ⟨hl j,hh⟩ x).symm
  change G.flat (slope (a.lowerAt (unpack n x)) (combine us (unit j)).1
    (combine us (unit j)).2.2) = _ at h
  rwa [combine_unit] at h

include a in
theorem realize (ho : ∀ j, o.Offset 0 (us j).1 (us j).2.1 (q j))
    (q0 : Fin l → ℕ) (hq : ∀ j, G.flat (q j) = unpack m (q0 j))
    (hl : ∀ j, (sl j).length = n)
    (he : ∀ j (i : Fin n) z, entry (cs i) (us j) (G.slot z).1 (G.slot z).2 =
      unpack m (sl j)[i.val]! z)
    (x y : ℕ) :
    ∃ p, o.Offset (a.lowerAt (unpack n x)) (combine us (unpack l y)).1
      (combine us (unpack l y)).2.1 p ∧ G.flat p = unpack m (applyBits (tags q0 sl x) y) := by
  let z := a.lowerAt (unpack n x)
  let K := J A.s 1 r.T r.C
  let f := fun j => q j + slope z (us j).1 (us j).2.2
  let R := o.restMap z K.mkQ (by rw [Submodule.ker_mkQ])
  have hr (j : Fin l) : R (restLin a (unit j)) = K.mkQ (f j) := by
    rw [show restLin a (unit j) = a.restAt (unit j) from rfl]
    have h0 : o.Offset 0 (a.restAt (unit j)).val.1 (a.restAt (unit j)).val.2.1 (q j) := by
      simp only [BasisTest.restAt,combine_unit]; exact ho j
    unfold R
    rw [o.rest_affine,o.restMap_apply _ _ _ _ h0]
    simp only [f,BasisTest.restAt,combine_unit,map_add]
  refine ⟨combine f (unpack l y),?_,?_⟩
  · apply (o.rest_exact z (restLin a (unpack l y)) _).mp
    change (R.comp (restLin a)) (unpack l y) = (K.mkQ.comp (combine f)) (unpack l y)
    rw [← vec_units (unpack l y),map_sum,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul,map_smul,LinearMap.comp_apply,LinearMap.comp_apply,hr,combine_unit]
  · have hh : Table1 (G.flat.comp (combine f)) (tags q0 sl x) := by
      refine ⟨List.length_ofFn,fun j => ?_⟩
      rw [LinearMap.comp_apply,combine_unit]
      have hget : (tags q0 sl x)[j.val]! = q0 j ^^^ applyBits (sl j) x := by
        simp [tags,getElem!_pos,show j.val < l from j.isLt]
      rw [hget,unpack_xor,← hq,← slope_flat a G sl hl he]
      exact map_add G.flat _ _
    exact (hh.apply y).symm

#print axioms realize

end Table
end Gruppen2048.Binary.Fourth.Layer.Fast
