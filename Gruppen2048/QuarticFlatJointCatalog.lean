module

public import Gruppen2048.QuarticFlatJointMotionPlane
public import Gruppen2048.CubicPlanesId

/-! Certificate for a complete list of spaces of linear factors. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Incidence

variable {d r k : ℕ} {g P : BasisChange d} {C C' : Covec d} {X X' : Floor d r}
    {K K' B : BasisChange k} {M M' : Marks d k} {Q Q' : Rows d k}

open Third.Pairing

variable {i : Fin d} {z : ℕ} {gs as : List ℕ}

variable {m : ℕ} {ps : Places} {f f' : Flags g r} {js js' : List ℕ}
    {J J' : Submodule F (Covec d)}

variable {ls : List (List ℕ)} {a b : ℕ}

open Module

abbrev PlaneSpace (d r : ℕ) := {J : Submodule F (Covec d) // finrank F J = r}

scoped instance finitePlaneSpace : Finite (PlaneSpace d r) :=
  Finite.of_injective (fun t : PlaneSpace d r => (t.val : Set (Covec d)))
    (fun _ _ h => Subtype.ext (SetLike.coe_injective h))

theorem planes_count (h : r ≤ d) : Nat.card (PlaneSpace d r) = frames d r / frames r r := by
  have hd : finrank F (Covec d) = d := (Code.coordinates d).finrank_eq.trans (Interval.finrank_vec_frames d)
  have he := Interval.planes_id (V := Covec d) r (h.trans_eq hd.symm)
  rw [hd] at he
  rw [← he]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun J =>
    ⟨fun hJ => ⟨Interval.stable_id J,hJ⟩,fun hJ => hJ.2⟩)

def goodBasis (d r : ℕ) (js : List ℕ) :=
  js.length == r && (js.all fun x => decide (x < 2^d)) && boundedRank d js == r

structure Catalog (d r : ℕ) (ls : List (List ℕ)) : Prop where
  small : r ≤ d
  count : ls.length = frames d r / frames r r
  valid : ls.all (goodBasis d r) = true
  sep : ls.Pairwise (fun xs ys => boundedRank d (xs ++ ys) ≠ r)

noncomputable def factorSpan (d : ℕ) (js : List ℕ) :=
  Submodule.span F (vectors (Code.coordinates d) js)

theorem Catalog.entry (h : Catalog d r ls) (ha : a < ls.length) :
    Span (Code.coordinates d) (factorSpan d ls[a]!) ls[a]! ∧
      finrank F (factorSpan d ls[a]!) = r ∧ ls[a]!.length = r := by
  rw [getElem!_pos ls a ha]
  have hv := List.all_eq_true.mp h.valid _ (List.getElem_mem ha)
  simp only [goodBasis,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_iff] at hv
  have hs : Span (Code.coordinates d) (factorSpan d ls[a]) ls[a] := ⟨hv.1.2,rfl⟩
  exact ⟨hs,hs.rank.symm.trans hv.2,hv.1.1⟩

theorem Catalog.unique (h : Catalog d r ls) (ha : a < ls.length) (hb : b < ls.length)
    (he : factorSpan d ls[a]! = factorSpan d ls[b]!) : a = b := by
  have hn {i j} (hi : i < ls.length) (hj : j < ls.length) (hij : i < j)
      (hs : factorSpan d ls[i]! = factorSpan d ls[j]!) : False := by
    have hh := ((h.entry hi).1.append (h.entry hj).1).rank
    rw [hs,sup_idem,(h.entry hj).2.1,getElem!_pos ls i hi,getElem!_pos ls j hj] at hh
    exact List.pairwise_iff_get.mp h.sep ⟨i,hi⟩ ⟨j,hj⟩ hij hh
  exact le_antisymm (le_of_not_gt fun h => hn hb ha h he.symm) (le_of_not_gt fun h => hn ha hb h he)

theorem Catalog.covers (h : Catalog d r ls) (J : PlaneSpace d r) :
    ∃ a < ls.length, factorSpan d ls[a]! = J.val := by
  let L (i : Fin ls.length) : PlaneSpace d r := ⟨_,(h.entry i.isLt).2.1⟩
  have hi : Function.Injective L := fun i j he =>
    Fin.ext (h.unique i.isLt j.isLt (congrArg Subtype.val he))
  have hb : Function.Bijective L :=
    (Nat.bijective_iff_injective_and_card _).mpr ⟨hi,by rw [Nat.card_fin,h.count,planes_count h.small]⟩
  obtain ⟨i,rfl⟩ := hb.2 J
  exact ⟨i.val,i.isLt,rfl⟩

end Gruppen2048.Binary.Fourth.Flat.Joint
