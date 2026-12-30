module

public import Gruppen2048.CubicSmallRoster
public import Gruppen2048.CubicSupportScore

/-! Fourth moments of weighted supports in the row space. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Tint

open Pairing Wide Support Witness

variable {d n e : ℕ} {ps : Places} {s t : Family d e}

def basic (d m e : ℕ) (T : Tables) (r : Row) : Bool :=
  Nat.beq r.rs.length e && (r.rs.all fun x => Nat.blt x (2^m)) && Nat.beq (bitRank r.rs) e &&
  Nat.beq (code d T.a T.b T.c r.rs) r.colors && sameList (r.rs.map fun x => applyBits T.v x) r.words &&
  goodChain d r.steps && Nat.blt 0 r.stab &&
  Nat.beq (solveDim d T.s r.rs) r.dim &&
  Nat.beq ((List.range (2^d)).map fun x => shadeOf r.colors x^3).sum r.sig

def stamp (d e : ℕ) (r : Row) : ℕ :=
  ((List.range (2^e)).map fun a =>
    let w := applyBits r.words a
    ((List.range (2^d)).map fun x => if w.testBit x then shadeOf r.colors x else 0).sum ^ 4).sum

noncomputable def moment (s : Family d e) : ℕ :=
  ∑ a : Vec e, (∑ x : Vec d, if formMap e a (quad s x) = 1 then shade s x else 0)^4

noncomputable def dual (e : ℕ) : Vec e ≃ₗ[F] Module.Dual F (Vec e) :=
  LinearEquiv.ofInjectiveOfFinrankEq (formMap e) formMap_injective (by
    change _ = Module.finrank F (Vec e →ₗ[F] F)
    rw [Module.finrank_linearMap]; simp)

theorem moment_move (P : First d) (he : movedSpace P (middleSpace s) = middleSpace t) :
    moment s = moment t := by
  obtain ⟨Q,hq⟩ := (middle_match_iff _ _ _).mp he
  let R := ((dual e).trans Q.symm.dualMap).trans (dual e).symm
  have hr (a : Vec e) (x : Vec e) : formMap e (R a) (Q x) = formMap e a x := by
    change dual e ((dual e).symm (Q.symm.dualMap (dual e a))) (Q x) = dual e a x
    rw [LinearEquiv.apply_symm_apply]
    change dual e a (Q.symm (Q x)) = _
    rw [LinearEquiv.symm_apply_apply]
  unfold moment
  rw [← R.toEquiv.sum_comp (fun a =>
    (∑ x : Vec d, if formMap e a (quad t x) = 1 then shade t x else 0)^4)]
  refine Finset.sum_congr rfl fun a _ => congrArg (· ^ 4) ?_
  rw [← P.toEquiv.sum_comp (fun x =>
    if formMap e (R.toEquiv a) (quad t x) = 1 then shade t x else 0)]
  refine Finset.sum_congr rfl fun x _ => ?_
  change _ = if formMap e (R a) (quad t (P x)) = 1 then shade t (P x) else 0
  rw [← hq,hr,shade_move hq]

theorem dot {ws : List ℕ} (hw : ws.length = e) (a x : ℕ) (hx : x < 2^d) :
    formMap e (unpack e a) (unpack e (valueOf ws x)) =
      unpack (2^d) (applyBits ws a) ⟨x,hx⟩ := by
  rw [formMap_apply,unpack_applyBits hw,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [valueOf,unpack,unpack,pack_bit _ (i.isLt.trans_eq hw.symm)]
  rfl

theorem stamp_eq (hp : GoodPlaces d n ps) (hd : d ≤ 6) {r : Row}
    (hr : SolveRows hp s r.rs) (hc : basic d n e (tables d ps) r = true) :
    stamp d e r = moment s := by
  simp only [basic,Bool.and_eq_true,Nat.beq_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hl,_⟩,_⟩,h1⟩,h2⟩,_⟩,_⟩,_⟩,_⟩ := hc
  have hw := sameList_eq h2
  have len : r.words.length = e := by rw [← hw,List.length_map,hl]
  rw [moment,unpack_sum,stamp]
  refine congrArg List.sum (List.map_congr_left fun a _ => congrArg (· ^ 4) ?_)
  rw [unpack_sum]
  refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  obtain ⟨hcol,_,he⟩ := Cross.paint_matches hp hd hr x (List.mem_range.mp hx)
  change shadeOf (code d _ _ _ r.rs) x = _ at hcol
  change unpack e (valueOf (r.rs.map _) x) = _ at he
  simp only [tables] at h1 hw
  rw [h1] at hcol
  rw [hw] at he
  rw [← he,dot len a x (List.mem_range.mp hx),hcol]
  cases h : (applyBits r.words a).testBit x <;> simp [unpack,h]

#print axioms stamp_eq
#print axioms moment_move

end Gruppen2048.Binary.Third.Small.Tint
